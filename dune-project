(lang dune 3.21)
(name rocq-promising-ldrf)
(using coq 0.8)

(source (github snu-sf/promising-ldrf-coq))
(license "BSD-2-Clause")
(authors
  "Sung-Hwan Lee <sunghwan.lee@sf.snu.ac.kr>"
  "Minki Cho <minki.cho@sf.snu.ac.kr>"
  "Anton Podkopaev <podkopaev@mpi-sws.org>"
  "Soham Chakraborty <soham@cse.iitd.ac.in>"
  "Chung-Kil Hur <gil.hur@sf.snu.ac.kr>"
  "Ori Lahav <orilahav@tau.ac.il>"
  "Viktor Vafeiadis <viktor@mpi-sws.org>"
)
(maintainers "yeji.han@sf.snu.ac.kr")

(package
 (name rocq-promising-ldrf)
 (synopsis "Rocq formalization of local DRF theorems for the Promising semantics")
 (depends
  (coq-core (>= 9.0))
  rocq-stdlib
  (coq-sflib (>= 2.1.0))
  (coq-paco (>= 4.2.3))
  (coq-promising-lib (>= 2.1.0))
  (dune (>= 3.21)))
 (maintainers "yeji.han@sf.snu.ac.kr"))
