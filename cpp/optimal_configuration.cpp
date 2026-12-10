#include <algorithm>
#include <array>
#include <charconv>
#include <cstddef>
#include <exception>
#include <gmpxx.h>
#include <iostream>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

using Rational = mpq_class;
using Integer = mpz_class;

struct Point {
    Rational x, y;
};

Point operator+(const Point& a, const Point& b) {
    return {a.x + b.x, a.y + b.y};
}

Point operator-(const Point& a, const Point& b) {
    return {a.x - b.x, a.y - b.y};
}

Point operator*(const Point& a, const Rational& scale) {
    return {a.x * scale, a.y * scale};
}

Point perpendicular(const Point& a) {
    return {-a.y, a.x};
}

Rational dot(const Point& a, const Point& b) {
    return a.x * b.x + a.y * b.y;
}

Rational det(const Point& a, const Point& b) {
    return a.x * b.y - a.y * b.x;
}

Rational square(const Rational& x) {
    return x * x;
}

struct Lollipop {
    std::size_t cluster;
    Point center;
    Rational radius;
    Point direction;
};

const std::array<Lollipop, 4> base = {{
    {0, {Rational(-109, 10), Rational(11, 25)}, 10, {1, 0}},
    {1, {0, 0}, 1, {Rational(12, 13), Rational(5, 13)}},
    {2, {Rational(141, 20), Rational(-31, 4)}, 10, {Rational(-3, 5), Rational(4, 5)}},
    {3, {7, Rational(423, 50)}, 10, {Rational(-3, 5), Rational(-4, 5)}},
}};

std::array<std::size_t, 4> optimal_sizes(std::size_t n) {
    constexpr std::array<std::array<std::size_t, 4>, 16> residue_sizes = {{
        {0, 0, 0, 0}, {1, 0, 0, 0}, {1, 0, 1, 0}, {1, 0, 1, 1},
        {1, 1, 1, 1}, {1, 1, 2, 1}, {1, 1, 2, 2}, {2, 1, 2, 2},
        {2, 1, 3, 2}, {2, 1, 3, 3}, {2, 2, 3, 3}, {2, 2, 4, 3},
        {2, 2, 4, 4}, {3, 2, 4, 4}, {3, 3, 4, 4}, {3, 3, 5, 4},
    }};
    auto sizes = residue_sizes[n % 16];
    const std::size_t quotient = n / 16;
    sizes[0] += 3 * quotient;
    sizes[1] += 3 * quotient;
    sizes[2] += 5 * quotient;
    sizes[3] += 5 * quotient;
    return sizes;
}

Lollipop pivot_copy(const Lollipop& seed, const Rational& t) {
    const Rational denominator = 1 + square(t);
    const Rational cosine = (1 - square(t)) / denominator;
    const Rational sine = 2 * t / denominator;
    const Point direction = seed.direction * cosine + perpendicular(seed.direction) * sine;
    const Point center = seed.center + (seed.direction - direction) * (seed.radius / 2);
    return {seed.cluster, center, seed.radius, direction};
}

// A point of the form offset + multiplier * sqrt(radicand).
struct RadicalPoint {
    Point offset, multiplier;
    Rational radicand;
};

int radical_sign(const Rational& a, const Rational& b, const Rational& d) {
    const int rational_sign = sgn(a);
    if (b == 0 || d == 0) {
        return rational_sign;
    }
    const int root_sign = sgn(b);
    if (a == 0 || rational_sign == root_sign) {
        return root_sign;
    }
    const Rational difference = square(a) - square(b) * d;
    return rational_sign * sgn(difference);
}

bool contains(const Lollipop& lollipop, const RadicalPoint& point) {
    const Point relative = point.offset - lollipop.center;
    const Rational circle_constant = dot(relative, relative)
        + dot(point.multiplier, point.multiplier) * point.radicand - square(lollipop.radius);
    if (radical_sign(circle_constant, 2 * dot(relative, point.multiplier), point.radicand) == 0) {
        return true;
    }
    return radical_sign(det(relative, lollipop.direction),
                        det(point.multiplier, lollipop.direction), point.radicand) == 0
        && radical_sign(dot(relative, lollipop.direction) - lollipop.radius,
                         dot(point.multiplier, lollipop.direction), point.radicand) >= 0;
}

struct StemCircle {
    Rational projection, discriminant;
};

StemCircle stem_circle(const Lollipop& stem, const Lollipop& circle) {
    const Point displacement = circle.center - stem.center;
    const Rational projection = dot(displacement, stem.direction);
    return {projection, square(projection) - dot(displacement, displacement) + square(circle.radius)};
}

std::optional<std::pair<Rational, Rational>> stem_parameters(const Lollipop& a, const Lollipop& b) {
    const Rational determinant = det(a.direction, b.direction);
    if (determinant == 0) {
        return std::nullopt;
    }
    const Point displacement = b.center - a.center;
    return std::pair<Rational, Rational>{
        det(displacement, b.direction) / determinant,
        det(displacement, a.direction) / determinant,
    };
}

bool exceptional_direction(const Lollipop& stem, const Lollipop& circle) {
    return stem.cluster == 1 && circle.cluster == 0;
}

bool strict_stem_circle(const Lollipop& stem, const Lollipop& circle) {
    const StemCircle intersection = stem_circle(stem, circle);
    const Rational distance = intersection.projection - stem.radius;
    if (exceptional_direction(stem, circle)) {
        return distance < 0 && square(distance) > intersection.discriminant;
    }
    return distance > 0 && intersection.discriminant > 0
        && square(distance) > intersection.discriminant;
}

bool strict_cross_pair(const Lollipop& a, const Lollipop& b) {
    const Point displacement = b.center - a.center;
    const Rational squared_distance = dot(displacement, displacement);
    if (squared_distance <= square(a.radius - b.radius)
        || squared_distance >= square(a.radius + b.radius)) {
        return false;
    }
    const auto parameters = stem_parameters(a, b);
    return parameters && parameters->first > a.radius && parameters->second > b.radius
        && strict_stem_circle(a, b) && strict_stem_circle(b, a);
}

void add_stem_circle(const Lollipop& stem, const Lollipop& circle,
                     std::vector<RadicalPoint>& points) {
    const StemCircle intersection = stem_circle(stem, circle);
    if (intersection.discriminant < 0) {
        return;
    }
    const Point offset = stem.center + stem.direction * intersection.projection;
    for (const int sign : {-1, 1}) {
        if (sign == 1 && intersection.discriminant == 0) {
            break;
        }
        if (radical_sign(intersection.projection - stem.radius, sign,
                         intersection.discriminant) >= 0) {
            points.push_back({offset, stem.direction * sign, intersection.discriminant});
        }
    }
}

void add_pair_intersections(const Lollipop& a, const Lollipop& b,
                            std::vector<RadicalPoint>& points) {
    const std::size_t start = points.size();
    const Point displacement = b.center - a.center;
    const Rational squared_distance = dot(displacement, displacement);
    const Rational projection = (squared_distance + square(a.radius) - square(b.radius))
        / (2 * squared_distance);
    const Point foot = displacement * projection;
    const Rational radicand = (square(a.radius) - dot(foot, foot)) / squared_distance;
    if (radicand <= 0) {
        throw std::logic_error("Expected two circle crossings");
    }
    const Point normal = perpendicular(displacement);
    const Point offset = a.center + foot;
    points.push_back({offset, normal, radicand});
    points.push_back({offset, normal * -1, radicand});
    add_stem_circle(a, b, points);
    add_stem_circle(b, a, points);
    const auto parameters = stem_parameters(a, b);
    if (!parameters) {
        throw std::logic_error("Expected distinct stem directions");
    }
    if (parameters->first >= a.radius && parameters->second >= b.radius) {
        points.push_back({a.center + a.direction * parameters->first, {0, 0}, 0});
    }
    const bool exceptional = exceptional_direction(a, b) || exceptional_direction(b, a);
    const std::size_t expected = a.cluster == b.cluster ? 4 : 7 - 2 * exceptional;
    if (points.size() - start != expected) {
        throw std::logic_error("Unexpected number of pair intersections");
    }
}

bool preserves_crossings(const Lollipop& candidate, const std::vector<Lollipop>& arrangement) {
    const auto compatible = [&](const Lollipop& other) {
        return other.cluster == candidate.cluster || strict_cross_pair(candidate, other);
    };
    // Keeping compatibility with the base positions lets later copies approach them.
    return std::all_of(base.begin(), base.end(), compatible)
        && std::all_of(arrangement.begin(), arrangement.end(), compatible);
}

void print_point(const Point& point) {
    std::cout << "[\"" << point.x << "\", \"" << point.y << "\"]";
}

void print_configuration(const std::array<std::size_t, 4>& sizes, const Integer& regions,
                         const std::vector<Lollipop>& arrangement) {
    std::cout << "{\n  \"regions\": " << regions << ",\n  \"cluster_sizes\": ["
              << sizes[0] << ", " << sizes[1] << ", " << sizes[2] << ", " << sizes[3]
              << "],\n  \"lollipops\": [";
    const char* separator = "\n";
    for (const Lollipop& lollipop : arrangement) {
        std::cout << separator << "    {\"cluster\": " << lollipop.cluster << ", \"center\": ";
        print_point(lollipop.center);
        std::cout << ", \"radius\": \"" << lollipop.radius << "\", \"direction\": ";
        print_point(lollipop.direction);
        std::cout << '}';
        separator = ",\n";
    }
    std::cout << (arrangement.empty() ? "]\n}\n" : "\n  ]\n}\n");
}

int main(int argc, char** argv) {
    std::size_t n = 0;
    if (argc != 2) {
        std::cerr << "Usage: optimal_configuration N\n";
        return 1;
    }
    const std::string_view input(argv[1]);
    const auto result = std::from_chars(input.data(), input.data() + input.size(), n);
    if (result.ec != std::errc{} || result.ptr != input.data() + input.size()) {
        std::cerr << "N must be a nonnegative integer that fits in size_t.\n";
        return 1;
    }

    try {
        const auto sizes = optimal_sizes(n);
        std::vector<Lollipop> arrangement;
        std::vector<RadicalPoint> intersections;
        Integer denominator = 16;
        for (const Lollipop& seed : base) {
            for (std::size_t placed = 0; placed < sizes[seed.cluster];) {
                Lollipop candidate = pivot_copy(seed, Rational(1, denominator));
                if (!preserves_crossings(candidate, arrangement)) {
                    denominator *= 2;
                    continue;
                }
                ++denominator;
                if (std::any_of(intersections.begin(), intersections.end(),
                                [&](const RadicalPoint& point) { return contains(candidate, point); })) {
                    continue;
                }
                for (const Lollipop& previous : arrangement) {
                    add_pair_intersections(candidate, previous, intersections);
                }
                arrangement.push_back(std::move(candidate));
                ++placed;
            }
        }
        const std::size_t residue = n % 16;
        const bool correction = residue == 1 || residue == 2 || residue == 8
            || residue == 14 || residue == 15;
        const Integer size(std::to_string(n));
        const Integer maximum = 97 * size * size / 32 - size + 1 - correction;
        const Integer attained = Integer(std::to_string(intersections.size())) + size + 1;
        if (attained != maximum) {
            throw std::logic_error("The construction did not attain the region maximum");
        }
        print_configuration(sizes, maximum, arrangement);
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
