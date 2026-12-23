CC = gcc
CFLAGS = -O3 -march=native
PROGS = m3 f3 transfer enum3

all: $(PROGS)
%: %.c
	$(CC) $(CFLAGS) -o $@ $<
check:
	python3 check_third_prime.py
	python3 check_diagonal.py
	python3 check_tables.py
clean:
	rm -rf $(PROGS) __pycache__
.PHONY: all check clean
