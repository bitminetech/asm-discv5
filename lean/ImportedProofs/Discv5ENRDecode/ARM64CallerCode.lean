import ImportedProofs.Discv5ENRDecode.ARM64CodeSite

namespace Discv5.ENRDecode.ARM64

open Arm64 Image

set_option maxRecDepth 20000
set_option maxHeartbeats 1350000

private theorem callOffset {base target}
    (parser : ParserCalls base target) (auth : AuthenticationCalls base target) (p : Nat × Callee)
    (member : p ∈ callSites) :
    ∃ imm : BitVec 26, target p.2 - (base + BitVec.ofNat 64 p.1) = imm.signExtend 64 <<< 2 := by
  simp only [callSites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, parser.zero⟩
  · exact ⟨_, parser.decode⟩
  · exact ⟨_, parser.seq⟩
  · exact ⟨_, parser.load .udp4⟩
  · exact ⟨_, parser.load .udp6⟩
  · exact ⟨_, parser.copy⟩
  · exact ⟨_, auth.decompress⟩
  · exact ⟨_, auth.point⟩
  · exact ⟨_, auth.signature⟩
  · exact ⟨_, auth.header⟩
  · exact ⟨_, auth.copy⟩
  · exact ⟨_, auth.content⟩
  · exact ⟨_, auth.verify⟩

private theorem templates : fixedWords.all safeWord = true := by decide +kernel

private theorem safeAt {ws : List (BitVec 32)} {i : Nat} (hi : i < ws.length)
    {d : BitVec 64} (link : ws[i]?.bind decode = some (.bl d)) :
    safeWord ws[i] = true := by
  rw [List.getElem?_eq_getElem hi, Option.bind_some] at link
  rw [safeWord, link]
  rfl

private theorem fixedAt {ws : List (BitVec 32)} {i : Nat} (hi : i < ws.length)
    {fixed : List (BitVec 32)} (all : fixed.all safeWord = true)
    (inside : i < fixed.length) (eq : ws[i]?.bind decode = fixed[i]?.bind decode) : safeWord ws[i] = true := by
  rw [List.getElem?_eq_getElem hi, Option.bind_some] at eq
  rw [safeWord, eq]
  rw [List.getElem?_eq_getElem inside, Option.bind_some]
  exact List.all_eq_true.mp all _ (List.getElem_mem inside)

private theorem checkedAssembly (base : BitVec 64) (ws : List (BitVec 32)) (h : ws.all safeWord = true) :
    scalarCode (Program.ofWords base ws [] noSyscalls).code = true :=
  (scalarCode_words ws).trans h

private theorem callerWords {base target} (parser : ParserCalls base target) (auth : AuthenticationCalls base target) :
    (words base target).all safeWord = true := by
  apply List.all_eq_true.mpr
  intro w member
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
  have inside : i < fixedWords.length := by simpa only [words, List.length_mapIdx] using hi
  cases site : callSites.lookup (4 * i) with
  | none => exact fixedAt hi templates inside (fixedInstruction (base := base) (target := target) site)
  | some callee =>
    have hit : (4 * i, callee) ∈ callSites := by
      obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp site
      rw [eq]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨imm, disp⟩ := callOffset parser auth _ hit
    exact safeAt hi (linkedInstruction (base := base) (target := target) (imm := imm) site inside disp)

theorem callerCode {base target} (parser : ParserCalls base target) (auth : AuthenticationCalls base target) :
    scalarCode (program base target).code = true :=
  checkedAssembly base (words base target) (callerWords parser auth)

private theorem safeBL {word : BitVec 32} {d : BitVec 64} (branch : decode word = some (.bl d)) :
    safeWord word = true := by rw [safeWord, branch]; rfl

theorem hashCode {base copy sha keccak calls m} (linked : HashImageMap base copy sha keccak calls m) :
    scalarCode (Discv5.Hash.ARM64.program base calls).code = true := by
  apply checkedAssembly base (Discv5.Hash.ARM64.words calls)
  simp only [Discv5.Hash.ARM64.words, List.all_cons, List.all_nil,
    safeBL linked.copyReloc, safeBL linked.relocations.shaBranch, safeBL linked.relocations.keccakBranch]
  decide +kernel

end Discv5.ENRDecode.ARM64
