import FiniteG3.SmallProof
import FiniteG3.PrimeBase

/-!
# Goldbach pairs in the initial interval

Bitwise translates of the prime sieve cover the even indices starting at four.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Small.Pairs

private def qs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601]

theorem witness (n : ℕ) (hn : 4 ≤ n) (he : Even n) (hu : n < 1892073) : Good n := by
  exact pairs (fun _ hp hq => PrimeBase.complete (by decide : 1892073 ≤ 10000000) hp hq)
    (by decide +kernel : (qs.all fun q => decide q.Prime) = true) (by decide +kernel) hn he hu

end FiniteG3.Small.Pairs
