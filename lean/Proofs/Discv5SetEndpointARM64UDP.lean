import Proofs.Discv5SetEndpointARM64StoreRun

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.EntrySet.ARM64 (piece)

set_option maxRecDepth 10500
set_option maxHeartbeats 2200000

def udpCallState (initial s : State) : State :=
  let a := writeAt s 0 (s.readReg64 (.gpr 19)) (sitePC initial.pc 45)
  let b := writeAt a 1 (s.readReg64 (.gpr 21)) (sitePC initial.pc 46)
  let c := writeAt b 2 (s.readReg64 (.gpr 22)) (sitePC initial.pc 47)
  let d := writeAt c 3 (s.sp+96#64) (sitePC initial.pc 48)
  writeAt d 4 (s.readReg64 (.gpr 23)) (sitePC initial.pc 49)

def udpLinked (initial s : State) : State :=
  linked initial (udpCallState initial s) 49 (entrySetPC initial.pc)

theorem udp_prefix {initial s : State} (entry : Entry initial) (here : Cursor initial 44 s) :
    Replay initial.pc (continuation initial) s ([44,45,46,47,48,49].map (marked initial)) (udpLinked initial s) := by
  let a := writeAt s 0 (s.readReg64 (.gpr 19)) (sitePC initial.pc 45)
  let b := writeAt a 1 (s.readReg64 (.gpr 21)) (sitePC initial.pc 46)
  let c := writeAt b 2 (s.readReg64 (.gpr 22)) (sitePC initial.pc 47)
  let d := writeAt c 3 (s.sp+96#64) (sitePC initial.pc 48)
  obtain ⟨first,ca⟩ := here.move (j:=45) entry 0 19 (by decide) rfl (by decide)
  obtain ⟨second,cb⟩ := ca.move (j:=46) entry 1 21 (by decide) rfl (by decide)
  have key : a.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) := write_other _ 0 21 _ _ (by decide)
  change Replay initial.pc (continuation initial) a [marked initial 45]
    (writeAt a 1 (a.readReg64 (.gpr 21)) (sitePC initial.pc 46)) at second
  change Cursor initial 46 (writeAt a 1 (a.readReg64 (.gpr 21)) (sitePC initial.pc 46)) at cb
  rw [key] at second cb
  obtain ⟨third,cc⟩ := cb.move (j:=47) entry 2 22 (by decide) rfl (by decide)
  have nameLength : b.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) := by
    unfold b a
    rw [write_other _ 1 22 _ _ (by decide),write_other _ 0 22 _ _ (by decide)]
  change Replay initial.pc (continuation initial) b [marked initial 46]
    (writeAt b 2 (b.readReg64 (.gpr 22)) (sitePC initial.pc 47)) at third
  change Cursor initial 47 (writeAt b 2 (b.readReg64 (.gpr 22)) (sitePC initial.pc 47)) at cc
  rw [nameLength] at third cc
  obtain ⟨fourth,cd⟩ := cc.add (j:=48) entry 3 .sp 96 rfl (by decide)
  obtain ⟨fifth,ce⟩ := Cursor.move (s:=d) (j:=49) entry cd 4 23 (by decide) rfl (by decide)
  have valueLength : d.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
    unfold d c b a
    rw [write_other _ 3 23 _ _ (by decide),write_other _ 2 23 _ _ (by decide),
      write_other _ 1 23 _ _ (by decide),write_other _ 0 23 _ _ (by decide)]
  rw [valueLength] at fifth ce
  have called := ce.link entry (-852#64) _ rfl (entry_calls initial.pc).2.2
  exact first.append (second.append (third.append (fourth.append (fifth.append called))))

theorem udp_registers {initial before s : State} {v6 : Bool} (ready : StoredPort initial before s v6) :
    (udpLinked initial s).readReg64 .x0 = initial.readReg64 .x0 ∧
    Discv5.EntrySet.ARM64.keyLoan (udpLinked initial s) = udpKey initial v6 ∧
    Discv5.EntrySet.ARM64.valueLoan (udpLinked initial s) = portBuffer initial := by
  refine ⟨ready.statePointer,?_,?_⟩
  · unfold Discv5.EntrySet.ARM64.keyLoan Discv5.EntrySet.ARM64.keyLength
    change (⟨s.readReg64 (.gpr 21),(s.readReg64 (.gpr 22)).toNat⟩ : Region) = _
    rw [ready.portName,ready.keyWidth,BitVec.toNat_ofNat]
    cases v6 <;> rfl
  · unfold Discv5.EntrySet.ARM64.valueLoan Discv5.EntrySet.ARM64.valueLength
    change (⟨s.sp+96#64,(s.readReg64 (.gpr 23)).toNat⟩ : Region) = _
    rw [ready.sp,ready.outputWidth,BitVec.toNat_ofNat]
    change (⟨localSP initial+96#64,portWidth (port initial).toNat % 2^64⟩ : Region) = _
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (port_width_bounds (port initial).toNat).2 (by decide : 2<2^64))]
    rfl

theorem udp_key_grant {initial before s : State} (entry : Entry initial) {v6 : Bool}
    (ready : StoredPort initial before s v6) : ChildInput initial (udpLinked initial s) (udpKey initial v6) := by
  have membership : udpKey initial v6 ∈ literals initial := by
    cases v6 <;> simp [udpKey,literals,literalBindings,literalRegion]
  exact external_input (u:=udpLinked initial s) entry ready.frame (udpKey initial v6) (by simp [membership]) (by simp [membership])
    (by simp [readRegions,membership])

theorem udp_value_grant {initial before s : State} (entry : Entry initial) {v6 : Bool}
    (ready : StoredPort initial before s v6) : ChildInput initial (udpLinked initial s) (portBuffer initial) := by
  refine ⟨fit_port_buffer entry,ready.bufferReadable,?_,?_⟩
  · intro a child included
    apply child_stack_disjoint entry child
    rw [port_buffer_eq] at included
    have split : piece (stack initial) 192 (portWidth (port initial).toNat) =
        piece (piece (stack initial) 96 112) 96 (portWidth (port initial).toNat) := by
      unfold piece
      rw [BitVec.add_assoc]
      rfl
    rw [split] at included
    have valid := Discv5.EntrySet.ARM64.piece_valid _ (stack_valid entry) (by change 96+112≤208; decide)
      (by change 96<208; decide)
    exact piece_contains valid (by have := (port_width_bounds (port initial).toNat).2; change 96+portWidth (port initial).toNat≤112; omega) included
  · intro a tableHit inside
    exact entry.stackApart (table initial) (by simp) a (port_buffer_stack entry inside) tableHit

end Discv5.SetEndpoint.ARM64
