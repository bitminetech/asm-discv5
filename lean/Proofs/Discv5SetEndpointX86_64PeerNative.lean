import Models.Discv5SetEndpointX86_64Public
import Proofs.Discv5SetEndpointX86_64PeerLeaf

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 8192

/-- Concrete per-instruction side conditions for an outside-loan peer byte.
These are discharged from reachability and the emitted access grants. -/
inductive PeerSafe (base : Val) (s : Cpu) (a : Val) (i : Instr) : Prop where
  | wrapper (fetched : fetch base s = some i)
      (reads : ∀ p n, (observe s i).read = some (p,n) → ∀ k < n, p + BitVec.ofNat 64 k ≠ a)
      (writes : ∀ p n, (observe s i).write = some (p,n) → ∀ k < n, a ≠ p + BitVec.ofNat 64 k)
      : PeerSafe base s a i
  | entry (fetched : Discv5.EntrySet.X86_64.fetch (entrySetTarget base) s = some i)
      (reads : ∀ p n, (Discv5.EntrySet.X86_64.observe s i).read = some (p,n) → ∀ k < n, p + BitVec.ofNat 64 k ≠ a)
      (writes : ∀ p n, (Discv5.EntrySet.X86_64.observe s i).write = some (p,n) → ∀ k < n, a ≠ p + BitVec.ofNat 64 k)
      : PeerSafe base s a i
  | copy (fetched : Discv5.Copy.X86_64.fetch (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget base)) s = some i)
      (direction : s.flags.df = false)
      (reads : ∀ p n, (Discv5.Copy.X86_64.observe s i).read = some (p,n) → ∀ k < n, p + BitVec.ofNat 64 k ≠ a)
      (writes : ∀ p, (Discv5.Copy.X86_64.observe s i).write = some p → a ≠ p) : PeerSafe base s a i
  | store (fetched : Discv5.StoreBE.X86_64.fetch (storeBETarget base) s = some i)
      (leaf : (Discv5.StoreBE.X86_64.observe s i).leaf = true)
      (reads : ∀ p n, (Discv5.StoreBE.X86_64.observe s i).read = some (p,n) → ∀ k < n, p + BitVec.ofNat 64 k ≠ a)
      (writes : ∀ p, (Discv5.StoreBE.X86_64.observe s i).write = some p → a ≠ p) : PeerSafe base s a i

def PeerCodeAway (base a : Val) : Prop :=
  (∀ i, i < Image.x86_64.length → base + BitVec.ofNat 64 i ≠ a) ∧
  (∀ i, i < Discv5.EntrySet.Image.x86_64.length → entrySetTarget base + BitVec.ofNat 64 i ≠ a) ∧
  (∀ i, i < Discv5.Copy.Image.x86_64.length → Discv5.EntrySet.X86_64.copyTarget (entrySetTarget base) + BitVec.ofNat 64 i ≠ a) ∧
  (∀ i, i < Discv5.StoreBE.X86_64.imageBytes.length → storeBETarget base + BitVec.ofNat 64 i ≠ a)

theorem peer_native_step {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8} {i : Instr}
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (live : s.ms = none) (fetched : nativeFetch base s = some i)
    (away : PeerCodeAway base a) (safe : PeerSafe base s a i) :
    NativeStep base t (step i t) ∧
      step i t = {step i s with mem := (step i t).mem} ∧
      PeerReadEq (step i t).mem ((step i s).mem.write a b) := by
  have live' : t.ms = none := (congrArg Cpu.ms regs).trans live
  have fetch' : nativeFetch base t = some i :=
    (peer_native_fetch regs memory away.1 away.2.1 away.2.2.1 away.2.2.2).trans fetched
  refine ⟨.step i live' fetch', ?_⟩
  cases safe with
  | wrapper f r w => exact peer_wrapper_step regs memory live (wrapper_fetch_instruction f) r w
  | entry f r w => exact peer_entry_step regs memory live (entry_fetch_instruction f) r w
  | copy f df r w =>
    have before : s.rip ≠ s.rip + 1#64 := by bv_decide
    exact peer_copy_step regs memory live before df f away.2.2.1 r w
  | store f leaf r w =>
    apply peer_store_step regs memory live f leaf
    · simpa [Discv5.StoreBE.X86_64.imageBytes, Discv5.StoreBE.Image.x86_64] using away.2.2.2
    · exact r
    · exact w

/-- A finite native run annotated with the local peer-disjointness obligations. -/
inductive PeerSafeRun (base stop a : Val) : Cpu → Nat → Cpu → Prop where
  | done (s : Cpu) : PeerSafeRun base stop a s 0 s
  | next {s t : Cpu} {n : Nat} (i : Instr) (running : s.rip ≠ stop)
      (live : s.ms = none) (fetched : nativeFetch base s = some i) (safe : PeerSafe base s a i)
      (rest : PeerSafeRun base stop a (step i s) n t) : PeerSafeRun base stop a s (n+1) t

theorem PeerSafeRun.peer {base stop a : Val} {b : BitVec 8} {s t patched : Cpu} {n : Nat}
    (run : PeerSafeRun base stop a s n t) (away : PeerCodeAway base a)
    (regs : patched = {s with mem := patched.mem}) (memory : PeerReadEq patched.mem (s.mem.write a b)) :
    ∃ finish, NativeRun base stop patched n finish ∧
      finish = {t with mem := finish.mem} ∧ PeerReadEq finish.mem (t.mem.write a b) := by
  induction run generalizing patched with
  | done => exact ⟨patched, .done _, regs, memory⟩
  | @next current finish n i running live fetched safe rest ih =>
    obtain ⟨step, sameRegs, sameMem⟩ := peer_native_step regs memory live fetched away safe
    obtain ⟨last, suffix, resultRegs, resultMem⟩ := ih sameRegs sameMem
    have pc := congrArg Cpu.rip regs
    have notStop : patched.rip ≠ stop := fun h => running (pc.symm.trans h)
    exact ⟨last, .next notStop step suffix, resultRegs, resultMem⟩

/-- A permitted independent peer byte is outside all code, literals and loans. -/
theorem outside_code_away {g : Grants} {initial : Cpu} {a : Val}
    (entry : Entry g initial) (outside : PeerOutside initial a) : PeerCodeAway initial.rip a := by
  have regionAway (region : Discv5.Baseline.Region) (member : region ∈ codeRegions initial) :
      ∀ i < region.size, region.base + BitVec.ofNat 64 i ≠ a := by
    intro i inside eq
    have located := Discv5.Bucket.X86_64.offset_in (entry.textValid region member) inside
    exact outside region (List.mem_append_left _ member) (eq ▸ located)
  refine ⟨?_,?_,?_,?_⟩
  · exact regionAway (callerCode initial) (by simp [codeRegions])
  · exact regionAway (entryCode initial) (by simp [codeRegions])
  · exact regionAway (copyCode initial) (by simp [codeRegions])
  · exact regionAway (storeCode initial) (by simp [codeRegions])

theorem outside_read_away {initial : Cpu} {a : Val} (outside : PeerOutside initial a)
    {region : Discv5.Baseline.Region} (member : region ∈ readRegions initial) {p : Val} {n : Nat}
    (inside : ∀ k < n, region.Contains (p + BitVec.ofNat 64 k)) :
    ∀ k < n, p + BitVec.ofNat 64 k ≠ a := by
  intro k fit eq
  exact outside region (List.mem_append_right _ member) (eq ▸ inside k fit)

theorem outside_write_away {initial : Cpu} {a : Val} (outside : PeerOutside initial a)
    {region : Discv5.Baseline.Region} (member : region ∈ writeRegions initial) {p : Val} {n : Nat}
    (inside : ∀ k < n, region.Contains (p + BitVec.ofNat 64 k)) :
    ∀ k < n, a ≠ p + BitVec.ofNat 64 k := by
  have readable : region ∈ readRegions initial := by
    simp only [writeRegions, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp [readRegions]
  intro k fit eq
  exact outside_read_away outside readable inside k fit eq.symm

end Discv5.SetEndpoint.X86_64
