BUILD_DIR := ./Plasmaduck
SRC_DIR := ./Plasmaduck

SRCS := $(shell find $(SRC_DIR) -name '*.agda')
AGDAI := $(shell find $(SRC_DIR) -name '*.agdai')
OBJS := $(SRCS:$(SRC_DIR)/%.agda=$(BUILD_DIR)/%.agdai)

$(BUILD_DIR)/%.agdai: $(SRC_DIR)/%.agda
	agda --safe $^

.PHONY: all clean
all: $(OBJS) 

clean:
	rm $(AGDAI)
