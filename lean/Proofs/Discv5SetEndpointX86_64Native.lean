import Models.Discv5SetEndpointX86_64Native
import Proofs.Discv5SetEndpointX86_64Completed
import Proofs.Discv5EntrySetX86_64Native

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem in_caller_of_fetch {g : Grants} {s v : Cpu} (entry : Entry g s) {i : Instr}
    (fetched : fetch s.rip v = some i) : (callerCode s).Contains v.rip := by
  unfold fetch at fetched
  dsimp only at fetched
  split at fetched
  · rename_i member
    have bound : (v.rip-s.rip).toNat < (callerCode s).size := by
      have all : ∀ j ∈ offsets, j < Image.x86_64.length := by decide +kernel
      exact all _ member
    have hit := offset_in (entry.textValid (callerCode s) (by simp [codeRegions])) bound
    change (callerCode s).Contains (s.rip + BitVec.ofNat 64 (v.rip-s.rip).toNat) at hit
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel] at hit
    exact hit
  · contradiction

theorem in_entry_of_fetch {g : Grants} {s v : Cpu} (entry : Entry g s) {i : Instr}
    (fetched : Discv5.EntrySet.X86_64.fetch (entrySetTarget s.rip) v = some i) :
    (entryCode s).Contains v.rip := by
  unfold Discv5.EntrySet.X86_64.fetch at fetched
  dsimp only at fetched
  split at fetched
  · rename_i member
    have bound : (v.rip-entrySetTarget s.rip).toNat < (entryCode s).size := by
      have all : ∀ j ∈ Discv5.EntrySet.X86_64.offsets, j < Discv5.EntrySet.Image.x86_64.length := by decide +kernel
      exact all _ member
    have hit := offset_in (entry.textValid (entryCode s) (by simp [codeRegions])) bound
    change (entryCode s).Contains (entrySetTarget s.rip + BitVec.ofNat 64 (v.rip-entrySetTarget s.rip).toNat) at hit
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel] at hit
    exact hit
  · contradiction

theorem in_copy_of_fetch {g : Grants} {s v : Cpu} (entry : Entry g s) {i : Instr}
    (fetched : Discv5.Copy.X86_64.fetch (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip)) v = some i) :
    (copyCode s).Contains v.rip := by
  unfold Discv5.Copy.X86_64.fetch at fetched
  dsimp only at fetched
  split at fetched
  · rename_i member
    have bound : (v.rip-Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip)).toNat < (copyCode s).size := by
      have all : ∀ j ∈ Discv5.Copy.X86_64.offsets, j < Discv5.Copy.Image.x86_64.length := by decide
      exact all _ member
    have hit := offset_in (entry.textValid (copyCode s) (by simp [codeRegions])) bound
    change (copyCode s).Contains (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip) +
      BitVec.ofNat 64 (v.rip-Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip)).toNat) at hit
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel] at hit
    exact hit
  · contradiction

theorem entry_native_region {g : Grants} {s v : Cpu} (entry : Entry g s) {i : Instr}
    (fetched : Discv5.EntrySet.X86_64.nativeFetch (entrySetTarget s.rip) v = some i) :
    (entryCode s).Contains v.rip ∨ (copyCode s).Contains v.rip := by
  unfold Discv5.EntrySet.X86_64.nativeFetch at fetched
  cases h : Discv5.EntrySet.X86_64.fetch (entrySetTarget s.rip) v with
  | some inst =>
    have same : inst = i := Option.some.inj (by simpa [h] using fetched)
    subst inst
    exact Or.inl (in_entry_of_fetch entry h)
  | none =>
    have copy : Discv5.Copy.X86_64.fetch (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip)) v = some i := by
      simpa [h] using fetched
    exact Or.inr (in_copy_of_fetch entry copy)

theorem no_caller_fetch {g : Grants} {s v : Cpu} (entry : Entry g s)
    (away : ¬(callerCode s).Contains v.rip) : fetch s.rip v = none := by
  cases h : fetch s.rip v with
  | none => rfl
  | some i => exact (away (in_caller_of_fetch entry h)).elim

theorem entry_native_lift {g : Grants} {s v w : Cpu} (entry : Entry g s) {stop : Address} {n : Nat}
    (run : Discv5.EntrySet.X86_64.NativeRun (entrySetTarget s.rip) stop v n w) :
    NativeRun s.rip (continuation s) v n w := by
  induction run with
  | done => exact .done _
  | @next q mid final count away step rest ih =>
    cases step with
    | step i live fetched =>
      have region := entry_native_region entry fetched
      have outside : ¬(callerCode s).Contains q.rip := by
        intro hit
        cases region with
        | inl child => exact caller_entry_apart entry _ hit child
        | inr child => exact caller_copy_apart entry _ hit child
      have running : q.rip ≠ continuation s := by
        intro eq
        cases region with
        | inl child => exact entry.returnOutside (entryCode s) (by simp [codeRegions]) (eq ▸ child)
        | inr child => exact entry.returnOutside (copyCode s) (by simp [codeRegions]) (eq ▸ child)
      have fetched' : nativeFetch s.rip q = some i := by simp [nativeFetch,no_caller_fetch entry outside,fetched]
      exact .next running (.step _ live fetched') ih

theorem entry_store_apart {g : Grants} {s : Cpu} (entry : Entry g s) :
    (entryCode s).Disjoint (storeCode s) := by
  intro a left right
  have low := entry.below
  change (entrySetTarget s.rip).toNat ≤ a.toNat ∧ a.toNat < (entrySetTarget s.rip).toNat+285 at left
  change (storeBETarget s.rip).toNat ≤ a.toNat ∧ a.toNat < (storeBETarget s.rip).toNat+31 at right
  unfold entrySetTarget at left
  unfold storeBETarget at right
  rw [BitVec.toNat_sub_of_le (by change 640 ≤ s.rip.toNat; omega)] at left
  rw [BitVec.toNat_sub_of_le (by change 5696 ≤ s.rip.toNat; omega)] at right
  simp only [BitVec.toNat_ofNat] at left right
  omega

theorem copy_store_apart {g : Grants} {s : Cpu} (entry : Entry g s) :
    (copyCode s).Disjoint (storeCode s) := by
  intro a left right
  have low := entry.below
  change (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip)).toNat ≤ a.toNat ∧
    a.toNat < (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip)).toNat+9 at left
  change (storeBETarget s.rip).toNat ≤ a.toNat ∧ a.toNat < (storeBETarget s.rip).toNat+31 at right
  rw [copy_base,BitVec.toNat_sub_of_le (by exact low)] at left
  unfold storeBETarget at right
  rw [BitVec.toNat_sub_of_le (by change 5696 ≤ s.rip.toNat; omega)] at right
  simp only [BitVec.toNat_ofNat] at left right
  omega

theorem in_store_of_fetch {g : Grants} {s v : Cpu} (entry : Entry g s) {i : Instr}
    (fetched : Discv5.StoreBE.X86_64.fetch (storeBETarget s.rip) v = some i) :
    (storeCode s).Contains v.rip := by
  have length : (Discv5.StoreBE.X86_64.memoryImage (storeBETarget s.rip) v.mem).length = 31 := by
    simp [Discv5.StoreBE.X86_64.memoryImage,Discv5.StoreBE.X86_64.imageBytes,Discv5.StoreBE.Image.x86_64]
  have bound : (v.rip-storeBETarget s.rip).toNat < 31 := by
    by_cases h : (v.rip-storeBETarget s.rip).toNat < 31
    · exact h
    · have gone : (Discv5.StoreBE.X86_64.memoryImage (storeBETarget s.rip) v.mem).drop
          (v.rip-storeBETarget s.rip).toNat = [] := List.drop_eq_nil_of_le (by rw [length]; omega)
      unfold Discv5.StoreBE.X86_64.fetch at fetched
      rw [gone] at fetched
      simp [Discv5.StoreBE.X86_64.decode] at fetched
  have hit := offset_in (entry.textValid (storeCode s) (by simp [codeRegions])) bound
  change (storeCode s).Contains (storeBETarget s.rip + BitVec.ofNat 64 (v.rip-storeBETarget s.rip).toNat) at hit
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel] at hit
  exact hit

theorem no_entry_native_fetch {g : Grants} {s v : Cpu} (entry : Entry g s)
    (inStore : (storeCode s).Contains v.rip) :
    Discv5.EntrySet.X86_64.nativeFetch (entrySetTarget s.rip) v = none := by
  cases h : Discv5.EntrySet.X86_64.nativeFetch (entrySetTarget s.rip) v with
  | none => rfl
  | some i =>
    cases entry_native_region entry h with
    | inl child => exact (entry_store_apart entry _ child inStore).elim
    | inr child => exact (copy_store_apart entry _ child inStore).elim

theorem store_native_lift {g : Grants} {s v w : Cpu} (entry : Entry g s)
    {events : List Discv5.StoreBE.X86_64.Observation}
    (run : Discv5.StoreBE.X86_64.Retires (storeBETarget s.rip) events v w) :
    NativeRun s.rip (continuation s) v events.length w := by
  induction run with
  | stop => exact .done _
  | @next q final instr tail live fetched rest ih =>
    have region := in_store_of_fetch entry fetched
    have outside : ¬(callerCode s).Contains q.rip := fun hit => caller_store_apart entry _ hit region
    have running : q.rip ≠ continuation s := fun eq =>
      entry.returnOutside (storeCode s) (by simp [codeRegions]) (eq ▸ region)
    have fetched' : nativeFetch s.rip q = some instr := by
      simp [nativeFetch,no_caller_fetch entry outside,no_entry_native_fetch entry region,fetched]
    exact .next running (.step _ live fetched') ih

theorem replay_native {g : Grants} {s v w : Cpu} (entry : Entry g s) {events : List Event}
    (run : Replay g s.rip (continuation s) v events w) :
    NativeRun s.rip (continuation s) v events.length w := by
  induction run with
  | done => exact .done _
  | @next q final tail i live away pc fetched rest ih =>
    have nf : nativeFetch s.rip q = some (instructionAt i) := by simp [nativeFetch,fetched]
    exact .next away (.step _ live nf) ih
  | entrySet i site pc link ready native rest ih =>
    have child := Discv5.EntrySet.X86_64.replay_native ready native.1
    rw [pc] at child
    have lifted := entry_native_lift entry child
    simpa only [List.length_append,List.length_map] using lifted.append ih
  | storeBE pc link ready native rest ih =>
    have child := store_native_lift entry native.retires
    simpa only [List.length_append,List.length_map] using child.append ih

/-- Every actual machine prefix extends to the same returning execution. -/
theorem native_termination {g : Grants} {s : Cpu} (entry : Entry g s) :
    ∃ t n, NativeRun s.rip (continuation s) s n t ∧ t.rip = continuation s ∧ t.ms = none ∧ n ≤ 13200 ∧
      ∀ u m, NativeRun s.rip (continuation s) s m u →
        ∃ k, NativeRun s.rip (continuation s) u k t ∧ m+k=n := by
  obtain ⟨t,events,done,bound,_,_,_⟩ := execution_raw entry
  have full := replay_native entry done.1
  exact ⟨t,events.length,full,done.2.1,done.2.2,bound,
    fun _ _ candidate => full.extension candidate done.2.1⟩

end Discv5.SetEndpoint.X86_64
