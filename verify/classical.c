/* Exhaustive classical optimum on M7 without using any symmetry.
   All 3^7 x 3^7 pairs of deterministic moves for players 1 and 2; the best
   reply of player 3 is found start by start. Integers only.
   Build: cc -O2 -o classical classical.c */
#include <stdio.h>
int main(void) {
  int N[7][3], k, best = -1;
  long attained = 0, pairs = 0;
  static int map[2187][7];
  for (int i = 0; i < 7; i++) {
    k = 0;
    for (int j = 0; j < 7; j++) {
      int s = (i + j) % 7;
      if (s == 0 || s == 1 || s == 3) N[i][k++] = j;
    }
  }
  for (int m = 0; m < 2187; m++)
    for (int x = 0, t = m; x < 7; x++, t /= 3) map[m][x] = N[x][t % 3];
  for (int m = 0; m < 2187; m++) {
    for (int n = 0; n < 2187; n++) {
      int cnt[7][7] = {{0}}, total = 0; /* cnt[z][a]: wins if player 3 goes z -> a */
      for (int x = 0; x < 7; x++)
        for (int y = 0; y < 7; y++) {
          int a = map[m][x];
          if (x == y || a != map[n][y]) continue;
          for (int z = 0; z < 7; z++)
            if (z != x && z != y) cnt[z][a]++;
        }
      for (int z = 0; z < 7; z++) {
        int b = 0;
        for (int i = 0; i < 3; i++)
          if (cnt[z][N[z][i]] > b) b = cnt[z][N[z][i]];
        total += b;
      }
      if (total > best) { best = total; attained = 0; }
      if (total == best) attained++;
      pairs++;
    }
  }
  printf("pairs examined: %ld\nclassical optimum: %d of 210\npairs attaining it: %ld\n", pairs, best, attained);
  return best == 7 ? 0 : 1;
}
