import Models.Discv5EntrySetX86_64Native
import Proofs.Discv5EntrySetX86_64Public

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

private theorem in_copy_of_fetch {g : Grants} {s v : Cpu} (entry : Entry g s) {i : Instr}
    (fetched : Discv5.Copy.X86_64.fetch (copyTarget s.rip) v = some i) :
    (copyCode s).Contains v.rip := by
  unfold Discv5.Copy.X86_64.fetch at fetched
  dsimp only at fetched
  split at fetched
  · rename_i member
    have bound : (v.rip-copyTarget s.rip).toNat < (copyCode s).size := by
      have all : ∀ j ∈ Discv5.Copy.X86_64.offsets, j < Discv5.Copy.Image.x86_64.length := by decide
      exact all _ member
    have hit := offset_in (entry.textValid (copyCode s) (by simp [codeRegions])) bound
    change (copyCode s).Contains (copyTarget s.rip + BitVec.ofNat 64 (v.rip-copyTarget s.rip).toNat) at hit
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel] at hit
    exact hit
  · contradiction

private theorem no_caller_fetch {g : Grants} {s v : Cpu} (entry : Entry g s)
    (inCopy : (copyCode s).Contains v.rip) : fetch s.rip v = none := by
  unfold fetch
  dsimp only
  split
  · rename_i member
    have bound : (v.rip-s.rip).toNat < (callerCode s).size := by
      have all : ∀ j ∈ offsets, j < Image.x86_64.length := by decide +kernel
      exact all _ member
    have hit := offset_in (entry.textValid (callerCode s) (by simp [codeRegions])) bound
    have inCaller : (callerCode s).Contains v.rip := by
      change (callerCode s).Contains (s.rip + BitVec.ofNat 64 (v.rip-s.rip).toNat) at hit
      rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel] at hit
      exact hit
    exact (entry.textSeparate _ inCaller inCopy).elim
  · rfl

private theorem copy_native {g : Grants} {s v w : Cpu} (entry : Entry g s)
    {ret : Address} {events : List Discv5.Copy.X86_64.Observation}
    (run : Discv5.Copy.X86_64.Retires (copyTarget s.rip) ret v events w) :
    NativeRun s.rip (continuation s) v events.length w := by
  induction run with
  | done => exact .done _
  | @next q final instr tail live _ fetched rest ih =>
    have inCopy := in_copy_of_fetch entry fetched
    have away : _ ≠ continuation s := fun eq => entry.returnOutside (copyCode s) (by simp [codeRegions]) (eq ▸ inCopy)
    have nf : nativeFetch s.rip q = some instr := by simp [nativeFetch,no_caller_fetch entry inCopy,fetched]
    exact .next away (.step _ live nf) ih

theorem replay_native {g : Grants} {s v w : Cpu} (entry : Entry g s) {events : List Event}
    (run : Replay s.rip (continuation s) v events w) :
    NativeRun s.rip (continuation s) v events.length w := by
  induction run with
  | done => exact .done _
  | @next q final tail i live away pc fetched rest ih =>
    have nf : nativeFetch s.rip q = some (instructionAt i) := by simp [nativeFetch,fetched]
    exact .next away (.step _ live nf) ih
  | copy i site pc link native rest ih =>
    have childRun := native.1
    rw [pc] at childRun
    have child := copy_native entry childRun
    simpa only [List.length_append,List.length_map] using child.append ih

theorem native_termination {g : Grants} {s : Cpu} (entry : Entry g s) :
    ∃ t n, NativeRun s.rip (continuation s) s n t ∧ t.rip = continuation s ∧ t.ms = none ∧ n ≤ 6500 ∧
      ∀ u m, NativeRun s.rip (continuation s) s m u →
        ∃ k, NativeRun s.rip (continuation s) u k t ∧ m+k=n := by
  obtain ⟨t,events,done,bound,_⟩ := bounded_termination entry
  have full := replay_native entry done.1
  exact ⟨t,events.length,full,done.2.1,done.2.2,bound,
    fun _ _ candidate => full.extension candidate done.2.1⟩

theorem native_prefix_progress {g : Grants} {s u : Cpu} (entry : Entry g s) {m : Nat}
    (candidate : NativeRun s.rip (continuation s) s m u) :
    m ≤ 6500 ∧ (u.rip = continuation s ∨ ∃ v, NativeStep s.rip u v) := by
  obtain ⟨t,n,full,returned,live,bound,extension⟩ := native_termination entry
  obtain ⟨k,following,count⟩ := extension u m candidate
  refine ⟨by omega,?_⟩
  cases following with
  | done => exact Or.inl returned
  | next _ step _ => exact Or.inr ⟨_,step⟩

end Discv5.EntrySet.X86_64
