import Proofs.Discv5EmitFoundX86_64Grants
import Proofs.Discv5EmitFoundX86_64Public
import Models.Discv5EmitFoundX86_64Native

namespace Discv5.EmitFound.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)
attribute [local irreducible] byteList
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem in_region {base pc : Address} {size : Nat}
    (valid : (Region.mk base size).Valid) (h : (pc - base).toNat < size) :
    (Region.mk base size).Contains pc := by
  have owned := offset_in valid h
  have addr : base + BitVec.ofNat 64 (pc - base).toNat = pc := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact addr ▸ owned

private theorem wrapper_location {g : Grants} {actual : Nat} {s u : Cpu} {i : Instr}
    (entry : Entry g actual s) (hit : fetch s.rip u = some i) : (callerCode s).Contains u.rip := by
  unfold fetch at hit
  dsimp only at hit
  split at hit
  next member =>
    have bounds : ∀ n ∈ offsets, n < 116 := by decide +kernel
    exact in_region (entry.codeValid (callerCode s) (by simp [imageRegions])) (bounds _ member)
  next _ => contradiction

private theorem action_location {g : Grants} {actual : Nat} {s u : Cpu} {i : Instr}
    (entry : Entry g actual s) (hit : Discv5.Action.X86_64.fetch (actionPC s.rip) u = some i) : (actionCode s).Contains u.rip := by
  unfold Discv5.Action.X86_64.fetch at hit
  dsimp only at hit
  split at hit
  next member =>
    have bounds : ∀ n ∈ Discv5.Action.X86_64.offsets, n < 100 := by decide +kernel
    exact in_region (entry.codeValid (actionCode s) (by simp [imageRegions])) (bounds _ member)
  next _ => contradiction

private theorem zero_location {g : Grants} {actual : Nat} {s u : Cpu} {i : Instr}
    (entry : Entry g actual s) (hit : Discv5.Zero.X86_64.fetch (zeroPC s.rip) u = some i) : (zeroCode s).Contains u.rip := by
  unfold Discv5.Zero.X86_64.fetch at hit
  dsimp only at hit
  split at hit
  next member =>
    have bounds : ∀ n ∈ Discv5.Zero.X86_64.offsets, n < 11 := by decide +kernel
    exact in_region (entry.codeValid (zeroCode s) (by simp [imageRegions])) (bounds _ member)
  next _ => contradiction

private theorem copy_location {g : Grants} {actual : Nat} {s u : Cpu} {i : Instr}
    (entry : Entry g actual s) (hit : Discv5.Copy.X86_64.fetch (copyPC s.rip) u = some i) : (copyCode s).Contains u.rip := by
  unfold Discv5.Copy.X86_64.fetch at hit
  dsimp only at hit
  split at hit
  next member =>
    have bounds : ∀ n ∈ Discv5.Copy.X86_64.offsets, n < 9 := by decide +kernel
    exact in_region (entry.codeValid (copyCode s) (by simp [imageRegions])) (bounds _ member)
  next _ => contradiction

private theorem regions_apart {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) :
    (callerCode s).Disjoint (actionCode s) ∧ (callerCode s).Disjoint (zeroCode s) ∧
    (callerCode s).Disjoint (copyCode s) ∧ (actionCode s).Disjoint (zeroCode s) ∧
    (actionCode s).Disjoint (copyCode s) ∧ (zeroCode s).Disjoint (copyCode s) := by
  obtain ⟨act, zero⟩ := action_layout entry
  have copy : (copyPC s.rip).toNat = s.rip.toNat - 10192 := BitVec.toNat_sub_of_le entry.codeBelow
  have lower := entry.codeBelow
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro a h k <;>
    simp only [Region.Contains, callerCode, actionCode, zeroCode, copyCode, act, zero, copy] at h k <;> omega

private theorem no_wrapper {g : Grants} {actual : Nat} {s u : Cpu} (entry : Entry g actual s)
    (outside : ¬(callerCode s).Contains u.rip) : fetch s.rip u = none := by
  cases h : fetch s.rip u with
  | none => rfl
  | some i => exact False.elim (outside (wrapper_location entry h))

private theorem no_action {g : Grants} {actual : Nat} {s u : Cpu} (entry : Entry g actual s)
    (outside : ¬(actionCode s).Contains u.rip) : Discv5.Action.X86_64.fetch (actionPC s.rip) u = none := by
  cases h : Discv5.Action.X86_64.fetch (actionPC s.rip) u with
  | none => rfl
  | some i => exact False.elim (outside (action_location entry h))

private theorem no_zero {g : Grants} {actual : Nat} {s u : Cpu} (entry : Entry g actual s)
    (outside : ¬(zeroCode s).Contains u.rip) : Discv5.Zero.X86_64.fetch (zeroPC s.rip) u = none := by
  cases h : Discv5.Zero.X86_64.fetch (zeroPC s.rip) u with
  | none => rfl
  | some i => exact False.elim (outside (zero_location entry h))

private theorem wrapper_segment {initial s t : Cpu} {events : List Access}
    (body : Replay initial.rip (continuation initial) s events t) :
    NativeRun initial.rip (continuation initial) s events.length t := by
  induction body with
  | done => exact .done _
  | next live away fetched tail ih =>
    apply NativeRun.next away (.step _ live ?_) ih
    simp only [nativeFetch, fetched, Option.orElse_some]

private theorem action_segment {g : Grants} {actual : Nat} {initial s t : Cpu} {events : List Access} {stop : Address}
    (entry : Entry g actual initial) (body : Discv5.Action.X86_64.Replay (actionPC initial.rip) stop s events t) :
    NativeRun initial.rip (continuation initial) s events.length t := by
  induction body with
  | done => exact .done _
  | @next current final i tail live away fetched rest ih =>
    have loc := action_location entry fetched
    have apart := (regions_apart entry).1
    have no : fetch initial.rip current = none := no_wrapper entry (fun hit => apart _ hit loc)
    have ret : current.rip ≠ continuation initial := by
      intro eq
      exact entry.returnApart (actionCode initial) (by simp [imageRegions]) (eq ▸ loc)
    apply NativeRun.next ret (.step i live ?_) ih
    simp only [nativeFetch, no, fetched, Option.orElse_none, Option.orElse_some]

private theorem zero_segment {g : Grants} {actual : Nat} {initial s t : Cpu}
    {events : List Discv5.Zero.X86_64.Observation} {stop : Address}
    (entry : Entry g actual initial) (body : Discv5.Zero.X86_64.Retires (zeroPC initial.rip) stop s events t) :
    NativeRun initial.rip (continuation initial) s events.length t := by
  induction body with
  | done => exact .done _
  | @next current final i tail live away fetched rest ih =>
    have loc := zero_location entry fetched
    have apart := regions_apart entry
    have n1 := no_wrapper entry (fun hit => apart.2.1 _ hit loc)
    have n2 := no_action entry (fun hit => apart.2.2.2.1 _ hit loc)
    have ret : current.rip ≠ continuation initial := by
      intro eq
      exact entry.returnApart (zeroCode initial) (by simp [imageRegions]) (eq ▸ loc)
    apply NativeRun.next ret (.step i live ?_) ih
    simp only [nativeFetch, n1, n2, fetched, Option.orElse_none, Option.orElse_some]

private theorem copy_segment {g : Grants} {actual : Nat} {initial s t : Cpu}
    {events : List Discv5.Copy.X86_64.Observation} {stop : Address}
    (entry : Entry g actual initial) (body : Discv5.Copy.X86_64.Retires (copyPC initial.rip) stop s events t) :
    NativeRun initial.rip (continuation initial) s events.length t := by
  induction body with
  | done => exact .done _
  | @next current final i tail live away fetched rest ih =>
    have loc := copy_location entry fetched
    have apart := regions_apart entry
    have n1 := no_wrapper entry (fun hit => apart.2.2.1 _ hit loc)
    have n2 := no_action entry (fun hit => apart.2.2.2.2.1 _ hit loc)
    have n3 := no_zero entry (fun hit => apart.2.2.2.2.2 _ hit loc)
    have ret : current.rip ≠ continuation initial := by
      intro eq
      exact entry.returnApart (copyCode initial) (by simp [imageRegions]) (eq ▸ loc)
    apply NativeRun.next ret (.step i live ?_) ih
    simp only [nativeFetch, n1, n2, n3, fetched, Option.orElse_none]

private theorem action_native {g : Grants} {actual : Nat} {initial s t : Cpu}
    {trace : Discv5.Action.X86_64.Transcript} (entry : Entry g actual initial)
    (pc : s.rip = actionPC initial.rip) (run : Discv5.Action.X86_64.Completed s t trace) :
    NativeRun initial.rip (continuation initial) s trace.length t := by
  cases run with
  | rejected body returned =>
    rw [pc] at body
    simpa [Discv5.Action.X86_64.Transcript.length, Discv5.Action.X86_64.Transcript.body,
      Discv5.Action.X86_64.Transcript.child] using action_segment entry body
  | appended before atZero _ zero after returned =>
    rw [pc] at before atZero after
    have first := action_segment entry before
    have zeroPc : _ = zeroPC initial.rip := atZero
    have child := zero.1
    rw [zeroPc] at child
    have middle := zero_segment entry child
    have last := action_segment entry after
    simpa [Discv5.Action.X86_64.Transcript.length, Discv5.Action.X86_64.Transcript.body,
      Discv5.Action.X86_64.Transcript.child, List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using (first.append middle).append last

theorem completed_native {g : Grants} {actual : Nat} {s t : Cpu} {trace : Transcript}
    (entry : Entry g actual s) (run : Completed s t trace) :
    NativeRun s.rip (continuation s) s trace.length t := by
  cases run with
  | dropped before pc _ acted _ branch _ _ after _ =>
    have pre := wrapper_segment before
    have action := action_native entry pc acted
    have body := wrapper_segment branch
    have finish := wrapper_segment after
    simpa [Transcript.length, Transcript.body, List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using ((pre.append action).append body).append finish
  | emitted before pc _ acted _ identifier atId _ idDone setup atRecord _ dataDone after _ =>
    have pre := wrapper_segment before
    have action := action_native entry pc acted
    have idSetup := wrapper_segment identifier
    have idCopy := idDone.1
    rw [atId] at idCopy
    have idCopy' := copy_segment entry idCopy
    have dataSetup := wrapper_segment setup
    have dataCopy := dataDone.1
    rw [atRecord] at dataCopy
    have dataCopy' := copy_segment entry dataCopy
    have finish := wrapper_segment after
    simpa [Transcript.length, Transcript.body, List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using ((((((pre.append action).append idSetup).append idCopy').append dataSetup).append dataCopy').append finish)

end Discv5.EmitFound.X86_64
