import SatCert.Examples.Paley17

/-! # Worked example, with symmetry breaking (tools/sat/symcheck_cnf.py → `card_lt_of_unsat_lex`)

symcheck_cnf.py found Aut = 136 (3 generators) on the non-edge clauses and appended one lex-leader chain per
generator (auxiliary variables from 226 = the input's NV + 1). Lean regenerates the whole CNF
(`familyCNF ++ lexChains`), replays the proof, re-checks each generator (`symOK`, `Perm`) by `decide`, and decodes
with `card_lt_of_unsat_lex`. -/

namespace SatCert.Examples.Paley17Sym

open SatEncodings SatCert.Examples.Paley17

/-- The verified generators found by tools/sat/symcheck_cnf.py (variable, image literal code). -/
def imgPairs : List (List (ℕ × ℕ)) :=
  [[(2, 28), (3, 20), (4, 12), (5, 4), (6, 30), (7, 22), (8, 14), (9, 6), (10, 32), (11, 24), (12, 16), (13, 8), (14, 34), (15, 26), (16, 18), (17, 10)],
   [(2, 6), (3, 10), (4, 14), (5, 18), (6, 22), (7, 26), (8, 30), (9, 34), (10, 4), (11, 8), (12, 12), (13, 16), (14, 20), (15, 24), (16, 28), (17, 32)],
   [(1, 4), (2, 6), (3, 8), (4, 10), (5, 12), (6, 14), (7, 16), (8, 18), (9, 20), (10, 22), (11, 24), (12, 26), (13, 28), (14, 30), (15, 32), (16, 34), (17, 2)]]

/-- The chain order (most significant first). -/
def vsOrder : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]


/-- A generator as a map from variables to literal codes (identity off its support). -/
def imgOf (pairs : List (ℕ × ℕ)) (v : ℕ) : ℕ := (pairs.lookup v).getD (pl v)

def imgs : List (ℕ → ℕ) := imgPairs.map imgOf

def F2 : List (List ℕ) := familyCNF 17 4 compat [] ++ lexChains vsOrder imgs 226

/-- Proof steps of `symSteps` (70 steps, 595 hints; CNF 632 clauses), packed 10 bits x 200 per chunk. -/
def symStepsD : List Nat := [0x151aa7b1ea9f67a9ec216281c00832409553953947cc8a10360b8295c2852ae834ed565c68023871a09ec151ea9f67a9ec1c0715200a81320320a1535500646c954d803404e5474c80d82e0a40725502064035c15308c220111b5480b00ded0500271c07009384702d400e539102479390251c040b100d1b3fc2738cc831cab238e51c42d084149fd0147137151ea9f67a9ec160711a008ab7ccc87c8274667e390ff2391a1c5ef4d9ed7b0547aa7d9ea7b0541c4681400cab31c20388fc3f4e0314aa02479388027c5f37c21f871ef7b5ec7aa200741b0667c9ec0f0240186679009e4005e99e402710011167900824005ea03e487a00400c01,
  0xd42405dc76b5c89f67a9f28a095a6004e53202f0a8ab238711521a05c244091f4f28b0ec380d5c7a2a7d9ea7c05da606c02559724e98f4742f400e5391ac3203e0a1c8104ab238711521a05c244091f4f28b0ec380d5c7a2a7d9ea7c089a605c026b1900f974565585d84171d926b5c8a280d69921008e3319000a91d63d3a5c957555744e023084aba251b3f8e1314aa238711503e0dc340c01603e87641ab9f67a08d8a0058f5c82a0a4c8555394750038cc76ac3e3950247e880dc340c2870558a2540263d730e9574f13b5643ea1d75641ab0318a414025c9560d93a47d1e408e5320ab7cdf27bd3c0e8330bc2a6368623871a09585cd8e,
  0x86a7ca540301401112940081d00442a50020640110294008170043da5002054010c6940080f0042ca50020340109a940080b00418a500201c0179e9300822006845c93a555574e17346d8f3fe91390c82ac8e1c692150430fc3c0e42b094107927d9ea8e075c2005ec7b4160403c9ec06084070091d4e90055c355d1c9645ac6b8300b8e5391ca794390f03f10de4a428e05dc25c4b100d3c47d59409750d1916b1ad72441a3de50e43c0fc437928e04dc25c4cd00d020d11f6b93c645595d17664c436bdca795574e91d404390f03f7928e05dc23341800d00474e34e83055dac5d18f6468d5c955a313846cfe388c72ac8e1c454868410ec38,
  0x51fad6b800c1200502aa2b700ce800433ad802044014753a0e157725746b19163ea9a669aabe9ba72b1ab411068014f299ad003414015669aacc03484015da9bac8034f40164ab100959005aea72b000d73005caabc0263c0179aae009a90043572d026b91f6453c5d15955d764e993474430e6a8a7299a6e9aa7aa905c2100572a6eac00d5400555a6aab00d3800538a66aa00d1c0051caa40240001406a8008e6004e5a62a700ccc004c8a5ea600cb0004aba5aa400c94005f5a5a9da8c047300123a7da88031e0017ca979f6a1011ca00471a56a000c5c005efa6695a7c04720011527aa7403100017b29d9ee9c011c6005b0a70025d401,
  0x1fba6a98af2bd014007fab7a62bb011d1005f8a9697ae804738017fe95ae40374c010e2b90081f]
noncomputable def symSteps : List Nat := KernelLrat.unpackC 10 200 831 symStepsD


/-- The kernel replays the certificate against `F2`, the family CNF followed by the lex-leader chains. -/
theorem cert2 : SatGlue.checkL F2 symSteps = true := by decide +kernel

/-- Each generator maps the non-edge clauses onto clauses of the same list (`symOK`). -/
theorem hsym : ∀ img ∈ imgs, symOK (nonEdgeClauses 17 compat ++ forbClauses []) img = true := by decide +kernel

/-- Each generator permutes the selector literals. -/
theorem hperm : ∀ img ∈ imgs, ((selectors 17).map (mapLit img)).Perm (selectors 17) := by decide +kernel

/-- Each generator maps the chain variables to literals of variables `≤ 17`. -/
theorem himg : ∀ img ∈ imgs, ∀ v ∈ vsOrder, img v / 2 ≤ 17 := by decide +kernel

/-- **The theorem again**, from the symmetry-broken certificate: no four vertices of the Paley graph on 17
vertices are pairwise adjacent (decoded with `card_lt_of_unsat_lex`). -/
theorem cliqueFree4' : G.CliqueFree 4 := by
  intro s hs
  let S : Finset ℕ := s.map ⟨Fin.val, Fin.val_injective⟩
  have hcard : S.card = 4 := by simp [S, hs.card_eq]
  have hlt := card_lt_of_unsat_lex (SatGlue.checkL_sound F2 symSteps cert2) (by simp) (by decide)
    (by norm_num) himg hsym hperm S
    (by
      intro v hv
      simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk] at hv
      obtain ⟨a, -, rfl⟩ := hv
      exact a.isLt)
    (by
      intro a ha b hb hab
      simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact hs.isClique ha' hb' (fun h => by subst h; exact lt_irrefl _ hab))
    (by simp)
  omega

end SatCert.Examples.Paley17Sym
