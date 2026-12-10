CXXFLAGS ?= -O2 -Wall -Wextra -Wpedantic
LDLIBS += -lgmpxx -lgmp

optimal_configuration: optimal_configuration.cpp
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $(LDFLAGS) $< $(LDLIBS) -o $@
