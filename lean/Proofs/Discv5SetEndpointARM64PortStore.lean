import Proofs.Discv5SetEndpointARM64Port
import Proofs.Discv5StoreBEARM64Contract

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Bucket.ARM64 (offset_in read32_agrees)
open Discv5.EntrySet.ARM64 (piece piece_valid)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def portBuffer (initial : State) : Region :=
  ⟨localSP initial+96#64,portWidth (port initial).toNat⟩

theorem port_width_bounds (n : Nat) : 0 < portWidth n ∧ portWidth n ≤ 2 := by
  unfold portWidth
  split <;> decide

def StoreArguments (initial s : State) : State :=
  let a := writeAt s 0 (s.sp+96#64) (sitePC initial.pc 41)
  let b := writeAt a 1 (s.readReg64 (.gpr 9)) (sitePC initial.pc 42)
  writeAt b 2 (s.readReg64 (.gpr 23)) (sitePC initial.pc 43)

theorem store_arguments {initial s : State} (entry : Entry initial) (here : Cursor initial 40 s) :
    Replay initial.pc (continuation initial) s [marked initial 40,marked initial 41,marked initial 42]
      (StoreArguments initial s) ∧ Cursor initial 43 (StoreArguments initial s) := by
  let a := writeAt s 0 (s.sp+96#64) (sitePC initial.pc 41)
  let b := writeAt a 1 (s.readReg64 (.gpr 9)) (sitePC initial.pc 42)
  obtain ⟨first,ca⟩ := here.add (j:=41) entry 0 .sp 96 rfl (by decide)
  obtain ⟨second,cb⟩ := ca.move (j:=42) entry 1 9 (by decide) rfl (by decide)
  have x9 : a.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) := write_other _ 0 9 _ _ (by decide)
  change Replay initial.pc (continuation initial) a [marked initial 41]
    (writeAt a 1 (a.readReg64 (.gpr 9)) (sitePC initial.pc 42)) at second
  change Cursor initial 42 (writeAt a 1 (a.readReg64 (.gpr 9)) (sitePC initial.pc 42)) at cb
  rw [x9] at second cb
  obtain ⟨third,done⟩ := cb.move (j:=43) entry 2 23 (by decide) rfl (by decide)
  have x23 : b.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
    unfold b
    rw [write_other _ 1 23 _ _ (by decide)]
    exact write_other _ 0 23 _ _ (by decide)
  change Replay initial.pc (continuation initial) b [marked initial 42]
    (writeAt b 2 (b.readReg64 (.gpr 23)) (sitePC initial.pc 43)) at third
  change Cursor initial 43 (writeAt b 2 (b.readReg64 (.gpr 23)) (sitePC initial.pc 43)) at done
  rw [x23] at third done
  exact ⟨first.append (second.append third),done⟩

def portStoreStart (initial s : State) : State :=
  linked initial (StoreArguments initial (chooseWidth initial s)) 43 (storeBEPC initial.pc)

theorem port_store_prefix {initial s : State} (entry : Entry initial) (here : Cursor initial 36 s) :
    Replay initial.pc (continuation initial) s
      ([36,37,38,39,40,41,42,43].map (marked initial)) (portStoreStart initial s) := by
  obtain ⟨before,c⟩ := choose_width entry here
  obtain ⟨args,last⟩ := store_arguments entry c
  exact before.append (args.append (last.link entry (-5692#64) _ rfl (store_call initial.pc)))

theorem Frame.storeImage {s : State} {m : Memory} (frame : Frame s m) (entry : Entry s) :
    Discv5.StoreBE.ARM64.HasImage (storeBEPC s.pc) m := by
  intro i
  obtain ⟨align,exec,word⟩ := entry.storeImage i
  refine ⟨align,(frame.executable _).trans exec,?_⟩
  apply (read32_agrees (before:=s.mem) ?_).trans word
  intro k fit
  apply frame.stable entry (r:=storeCode s) (by simp [textRegions]) (by simp [textRegions])
  have h : 4*i.val+k < (storeCode s).size := by
    change 4*i.val+k < 28
    have small : i.val < 7 := i.isLt
    omega
  have point := offset_in (entry.codeValid (storeCode s) (by simp [textRegions])) h
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at point
  exact point

theorem port_buffer_eq (s : State) :
    portBuffer s = piece (stack s) 192 (portWidth (port s).toNat) := by
  unfold portBuffer piece
  rw [local_base,BitVec.add_assoc]
  rfl

theorem port_buffer_stack {s : State} (entry : Entry s) {a : Address} (inside : (portBuffer s).Contains a) :
    (stack s).Contains a := by
  rw [port_buffer_eq] at inside
  exact piece_contains (stack_valid entry) (by
    change 192+portWidth (port s).toNat≤208
    have := (port_width_bounds (port s).toNat).2
    omega) inside

theorem store_outside {s : State} (entry : Entry s) :
    ¬ (storeCode s).Contains (sitePC s.pc 44) := by
  intro within
  have upper : s.pc.toNat+236 ≤ 2^64 := entry.codeValid (callerCode s) (by simp [textRegions])
  have lower := entry.below
  have pcNat : (sitePC s.pc 44).toNat = s.pc.toNat+176 := by
    unfold sitePC
    change (s.pc+176#64).toNat = _
    rw [BitVec.toNat_add,show (176#64).toNat = 176 from rfl,Nat.mod_eq_of_lt (by omega)]
  change (storeBEPC s.pc).toNat ≤ _ ∧ (sitePC s.pc 44).toNat < (storeBEPC s.pc).toNat+28 at within
  rw [pcNat,storeBEPC,BitVec.toNat_sub_of_le (by change 5520≤s.pc.toNat; omega)] at within
  change s.pc.toNat-5520 ≤ _ ∧ s.pc.toNat+176 < s.pc.toNat-5520+28 at within
  omega

theorem store_entry {initial s : State} (entry : Entry initial) (frame : Frame initial s.mem)
    (live : s.status = .Running) (pc : s.pc = storeBEPC initial.pc) (sp : s.sp = localSP initial)
    (link : s.readReg64 .lr = sitePC initial.pc 44)
    (output : Discv5.StoreBE.ARM64.output s = portBuffer initial) :
    Discv5.StoreBE.ARM64.Entry (storeBEPC initial.pc) s := by
  have fits : (portBuffer initial).Valid := by
    rw [port_buffer_eq]
    apply piece_valid _ (stack_valid entry)
    · change 192+portWidth (port initial).toNat ≤ 208
      have := (port_width_bounds (port initial).toNat).2
      omega
    · change 192<208
      decide
  refine ⟨frame.storeImage entry,live,pc,?_,entry.codeValid (storeCode initial) (by simp [textRegions]),
    output.symm ▸ fits,?_,sp.symm ▸ local_aligned entry,?_,?_,?_⟩
  · rw [output]
    exact Nat.le_trans (port_width_bounds _).2 (by decide)
  · unfold Discv5.StoreBE.ARM64.OutputGrant
    change ∀ i < (Discv5.StoreBE.ARM64.output s).size, _
    rw [output]
    intro i hi
    let a := (portBuffer initial).base+BitVec.ofNat 64 i
    have address : (stack initial).Contains a := port_buffer_stack entry (offset_in fits hi)
    have eq : a = (stack initial).base+BitVec.ofNat 64 (192+i) := by
      unfold a
      rw [port_buffer_eq]
      unfold piece
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
    refine ⟨?_,?_⟩
    · have target := split_grant entry (192+i) 1 (by
        change i<portWidth (port initial).toNat at hi
        have := (port_width_bounds (port initial).toNat).2
        omega)
      change s.mem.canWrite a 1 = true
      rw [eq]
      exact (frame.allPerm _ _ _).trans target
    · intro j hj same
      have there := offset_in (entry.codeValid (storeCode initial) (by simp [textRegions])) hj
      apply entry.stackApart (storeCode initial) (by simp [textRegions]) a address
      change a = storeBEPC initial.pc + BitVec.ofNat 64 j at same
      rw [same]
      exact there
  · rw [link]
    exact (entry.callerImage 44).1
  · rw [link,frame.executable]
    exact (entry.callerImage 44).2.1
  · rw [link]
    exact store_outside entry


theorem complete_store_memory {initial s : State} (checked : Equal Discv5.StoreBE.ARM64.requirements)
    (ready : Discv5.StoreBE.ARM64.Entry (storeBEPC initial.pc) s)
    (link : s.readReg64 .lr = sitePC initial.pc 44) :
    ∃ (t : State) (child : List Discv5.StoreBE.ARM64.Observation),
      Replay initial.pc (continuation initial) s (child.map Event.storeBE) t ∧
      Discv5.StoreBE.ARM64.Call (storeBEPC initial.pc) s t
        (5 * (Discv5.StoreBE.ARM64.output s).size+3) child ∧
      t.mem.readBytes (Discv5.StoreBE.ARM64.output s).base (Discv5.StoreBE.ARM64.output s).size =
        Discv5.StoreBE.encode (s.readReg64 .x1) (Discv5.StoreBE.ARM64.output s).size ∧
      t.mem = s.mem.writeBytes (Discv5.StoreBE.ARM64.output s).base
        (Discv5.StoreBE.encode (s.readReg64 .x1) (Discv5.StoreBE.ARM64.output s).size) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ Discv5.StoreBE.ARM64.keptState t = Discv5.StoreBE.ARM64.keptState s ∧
      child = Discv5.StoreBE.ARM64.publicTrace (storeBEPC initial.pc)
        (Discv5.StoreBE.ARM64.output s).base (Discv5.StoreBE.ARM64.output s).size := by
  obtain ⟨t,events,called,done,readback⟩ := complete_store_call (initial:=initial) checked ready.atEntry link ready
  obtain ⟨u,ex,_,mem,pc,_,live,_⟩ :=
    Discv5.StoreBE.ARM64.fetchedCall_effect ready.loaded ready.running ready.atEntry ready.length ready.writable
  have first : ∀ e ∈ Discv5.StoreBE.ARM64.publicTrace (storeBEPC initial.pc) (s.readReg64 .x0)
      (s.readReg64 .x2).toNat, e.fetch ≠ s.readReg64 .lr := by
    intro event member eq
    obtain ⟨i,fit,fetch⟩ := Discv5.StoreBE.ARM64.trace_fetches member
    apply ready.returnOutside
    rw [← eq,fetch]
    exact offset_in ready.imageFit (by change 4*i<28; omega)
  have unique := Discv5.StoreBE.ARM64.retires_first_unique ex done.retires pc done.returns first done.first
  have same := unique.1
  have abi := checked.abi _ s t _ events ready done
  exact ⟨t,events,called,done,readback,same ▸ mem,same ▸ live,abi.2.1,abi.1,unique.2.2.symm⟩

end Discv5.SetEndpoint.ARM64
