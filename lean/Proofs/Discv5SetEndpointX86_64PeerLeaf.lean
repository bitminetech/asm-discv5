import Proofs.Discv5SetEndpointX86_64PeerFetch
import Proofs.Discv5StoreBEX86_64Concurrency
import Proofs.Discv5CopyX86_64Concurrency

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 4096

/-- Reuse the registered encoder's concrete one-retirement peer theorem. -/
theorem peer_store_step {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8} {i : Instr}
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (live : s.ms = none) (fetch : Discv5.StoreBE.X86_64.fetch base s = some i)
    (leaf : (Discv5.StoreBE.X86_64.observe s i).leaf = true)
    (code : ∀ j, j < 31 → base + BitVec.ofNat 64 j ≠ a)
    (noRead : ∀ p n, (Discv5.StoreBE.X86_64.observe s i).read = some (p,n) → ∀ k < n, p + BitVec.ofNat 64 k ≠ a)
    (noWrite : ∀ p, (Discv5.StoreBE.X86_64.observe s i).write = some p → a ≠ p) :
    step i t = {step i s with mem := (step i t).mem} ∧
      PeerReadEq (step i t).mem ((step i s).mem.write a b) := by
  let obs := Discv5.StoreBE.X86_64.observe s i
  have one : Discv5.StoreBE.X86_64.Retires base [obs] s (step i s) :=
    .next live fetch (.stop _)
  obtain ⟨finish, path, related⟩ := Discv5.StoreBE.X86_64.retires_patch one a b code
    (by intro e member; simp only [List.mem_singleton] at member; subst e; exact leaf)
    (by intro e member; simp only [List.mem_singleton] at member; subst e; exact noRead)
    (by intro e member; simp only [List.mem_singleton] at member; subst e; exact noWrite)
    t ⟨regs,memory⟩
  have sameFetch := peer_store_fetch regs memory (by simpa [Discv5.StoreBE.X86_64.imageBytes,Discv5.StoreBE.Image.x86_64] using code)
  generalize equal : [obs] = trace at path
  cases path with
  | stop => simp at equal
  | @next start final inst tail live' fetched rest =>
    have instruction : inst = i := by rw [sameFetch,fetch] at fetched; exact (Option.some.inj fetched).symm
    subst inst
    have empty : tail = [] := by
      have length := congrArg List.length equal
      cases tail with
      | nil => rfl
      | cons head tail => simp at length
    subst tail
    cases rest
    exact related

/-- Reuse the copy contract on one actual retired instruction. -/
theorem peer_copy_step {base stop : Val} {s t : Cpu} {a : Val} {b : BitVec 8} {i : Instr}
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (live : s.ms = none) (before : s.rip ≠ stop) (direction : s.flags.df = false)
    (fetch : Discv5.Copy.X86_64.fetch base s = some i)
    (code : ∀ j, j < Discv5.Copy.Image.x86_64.length → base + BitVec.ofNat 64 j ≠ a)
    (noRead : ∀ p n, (Discv5.Copy.X86_64.observe s i).read = some (p,n) → ∀ k < n, p + BitVec.ofNat 64 k ≠ a)
    (noWrite : ∀ p, (Discv5.Copy.X86_64.observe s i).write = some p → a ≠ p) :
    step i t = {step i s with mem := (step i t).mem} ∧
      PeerReadEq (step i t).mem ((step i s).mem.write a b) := by
  let obs := Discv5.Copy.X86_64.observe s i
  have one : Discv5.Copy.X86_64.Retires base stop s [obs] (step i s) :=
    .next live before fetch (.done _)
  obtain ⟨finish, path, related⟩ := Discv5.Copy.X86_64.suffix_peer one direction a b code
    (by intro e member; simp only [List.mem_singleton] at member; subst e; exact noRead)
    (by intro e member; simp only [List.mem_singleton] at member; subst e; exact noWrite)
    t ⟨regs,memory⟩
  have sameFetch := peer_copy_fetch regs memory code
  generalize equal : [obs] = trace at path
  cases path with
  | done => simp at equal
  | @next start final inst tail live' before' fetched rest =>
    have instruction : inst = i := by rw [sameFetch,fetch] at fetched; exact (Option.some.inj fetched).symm
    subst inst
    have empty : tail = [] := by
      have length := congrArg List.length equal
      cases tail with
      | nil => rfl
      | cons head tail => simp at length
    subst tail
    cases rest
    exact related

end Discv5.SetEndpoint.X86_64
