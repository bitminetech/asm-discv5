import Proofs.Discv5SetEndpointARM64PortStore

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same)
open Discv5.Bucket.ARM64 (offset_in slot write_bytes_preserves_read)
open Discv5.Copy.ARM64 (writeBytes_outside)
open Discv5.EntrySet.ARM64 (piece read_piece piece_valid)

set_option maxRecDepth 10500
set_option maxHeartbeats 2000000

def portBytes (initial : State) : List (BitVec 8) :=
  Discv5.StoreBE.encode (port initial) (portWidth (port initial).toNat)

theorem fit_port_buffer {initial : State} (entry : Entry initial) : (portBuffer initial).Valid := by
  rw [port_buffer_eq]
  apply piece_valid _ (stack_valid entry)
  · change 192+portWidth (port initial).toNat ≤ 208
    have := (port_width_bounds (port initial).toNat).2
    omega
  · change 192<208
    decide

theorem written_at_port {initial : State} (entry : Entry initial) {m : Memory} {a : Address}
    (outside : ¬ (portBuffer initial).Contains a) :
    (m.writeBytes (portBuffer initial).base (portBytes initial)).cells a = m.cells a := by
  apply writeBytes_outside
  rintro ⟨i,fit,rfl⟩
  exact outside (offset_in (fit_port_buffer entry)
    (by simpa only [portBytes,Discv5.StoreBE.encode_length] using fit))

theorem buffer_does_not_spill {s : State} (entry : Entry s) {a : Address} (k j : Nat)
    (fits : k<12) (narrow : j<8) (saved : a = slot (localSP s) k+BitVec.ofNat 64 j) :
    ¬(portBuffer s).Contains a := by
  intro hit
  have stackOk := stack_valid entry
  change (stack s).base.toNat+208≤2^64 at stackOk
  rw [port_buffer_eq] at hit
  change ((stack s).base+BitVec.ofNat 64 192).toNat ≤ a.toNat ∧
    a.toNat < ((stack s).base+BitVec.ofNat 64 192).toNat+portWidth (port s).toNat at hit
  rw [BitVec.toNat_add,show (BitVec.ofNat 64 192).toNat = 192 from rfl,
    Nat.mod_eq_of_lt (by omega : (stack s).base.toNat+192<2^64)] at hit
  have address : a = (stack s).base+BitVec.ofNat 64 (96+(8*k+j)) := by
    rw [saved,slot,local_base,BitVec.add_assoc,BitVec.add_assoc,show 96#64 = BitVec.ofNat 64 96 from rfl,
      ← BitVec.ofNat_add,← BitVec.ofNat_add]
  have lower : a.toNat = (stack s).base.toNat+(96+(8*k+j)) := by
    rw [address,BitVec.toNat_add,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 96+(8*k+j)<2^64),
      Nat.mod_eq_of_lt (by omega : (stack s).base.toNat+(96+(8*k+j))<2^64)]
  omega

theorem Frame.portWrite {s : State} {m : Memory} (frame : Frame s m) (entry : Entry s) :
    Frame s (m.writeBytes (portBuffer s).base (portBytes s)) := by
  refine ⟨?_,?_⟩
  · intro a hs ht
    exact (written_at_port entry (fun hit => hs (port_buffer_stack entry hit))).trans (frame.outside a hs ht)
  · intro a
    rw [Discv5.Copy.ARM64.writeBytes_perm,frame.perms]

theorem SavedFrame.portWrite {s : State} {m : Memory} (saved : SavedFrame s m)
    (frame : Frame s m) (entry : Entry s) : SavedFrame s (m.writeBytes (portBuffer s).base (portBytes s)) := by
  refine ⟨(frame.portWrite entry).caller entry,?_,?_⟩
  · intro k hk
    apply Eq.trans _ (saved.words k hk)
    apply Discv5.Bucket.ARM64.read64_same
    intro j hj
    exact written_at_port entry (buffer_does_not_spill entry k j hk hj rfl)
  · intro k hk
    exact write_bytes_preserves_read _ _ _ _ _ (saved.grants k hk)

structure StoredPort (initial before t : State) (v6 : Bool) : Prop where
  cursor : Cursor initial 44 t
  frame : Frame initial t.mem
  saved : SavedFrame initial t.mem
  sp : t.sp = localSP initial
  mem : t.mem = before.mem.writeBytes (portBuffer initial).base (portBytes initial)
  readback : t.mem.readBytes (portBuffer initial).base (portBuffer initial).size = portBytes initial
  tableReadable : t.mem.canRead (table initial).base (table initial).size = true
  stackReadable : t.mem.canRead (piece (stack initial) 0 96).base 96 = true
  bufferReadable : t.mem.canRead (portBuffer initial).base (portBuffer initial).size = true
  statePointer : t.readReg64 (.gpr 19) = initial.readReg64 .x0
  portName : t.readReg64 (.gpr 21) = (udpKey initial v6).base
  keyWidth : t.readReg64 (.gpr 22) = BitVec.ofNat 64 (udpKey initial v6).size
  outputWidth : t.readReg64 (.gpr 23) = BitVec.ofNat 64 (portBuffer initial).size
  status : t.readReg64 (.gpr 24) = Discv5.EntrySet.ARM64.returnCode (afterAddress initial v6).1

theorem store_trace_length {base : Address} {s t : State} {events : List Discv5.StoreBE.ARM64.Observation}
    {n : Nat} (trace : Discv5.StoreBE.ARM64.Retires (Discv5.StoreBE.ARM64.program base) n events s t) :
    events.length = n := by
  induction trace with
  | refl => rfl
  | step _ _ ih => simp only [List.length_cons,ih]

theorem store_port {initial s : State} (entry : Entry initial) (checked : Equal Discv5.StoreBE.ARM64.requirements)
    (v6 : Bool) (ip : IPDone initial s v6) (nonzero : port initial ≠ 0#64) :
    ∃ (t : State) (events : List Discv5.StoreBE.ARM64.Observation),
      Replay initial.pc (continuation initial) s
        (portSetupEvents initial v6 ++ portDecisionEvents initial ++
          ([36,37,38,39,40,41,42,43].map (marked initial)) ++ events.map Event.storeBE) t ∧
      StoredPort initial s t v6 ∧ events.length ≤ 13 ∧
      events = Discv5.StoreBE.ARM64.publicTrace (storeBEPC initial.pc)
        (portBuffer initial).base (portBuffer initial).size := by
  obtain ⟨begun,destination⟩ := port_decision entry v6 ip
  rw [if_neg nonzero] at destination
  let x := portSelected initial s v6
  let u := portStoreStart initial x
  have prefixRun := port_store_prefix entry destination
  have uframe : Frame initial u.mem := ip.frame
  have usp : u.sp = localSP initial := ip.sp
  have val : x.readReg64 (.gpr 9) = port initial :=
    write_same (portReady initial s v6) 9 (port initial) (sitePC initial.pc 35) (by decide)
  have source : u.readReg64 .x1 = port initial := val
  have out : Discv5.StoreBE.ARM64.output u = portBuffer initial := by
    have sp := ip.sp
    change (⟨s.sp+96#64,portWidth (x.readReg64 (.gpr 9)).toNat % 2^64⟩ : Region) = _
    rw [val,sp,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (port_width_bounds _).2 (by decide))]
    rfl
  have uentry := store_entry entry uframe ip.cursor.running rfl usp (site_edge _ 43 44 4#64 (by decide)) out
  obtain ⟨t,events,called,done,readback,mem,live,sp,keeps,trace⟩ :=
    complete_store_memory (initial:=initial) checked uentry (site_edge _ 43 44 4#64 (by decide))
  have finalMem : t.mem = s.mem.writeBytes (portBuffer initial).base (portBytes initial) := by
    have changeMem : t.mem = u.mem.writeBytes (Discv5.StoreBE.ARM64.output u).base
        (Discv5.StoreBE.encode (u.readReg64 .x1) (Discv5.StoreBE.ARM64.output u).size) := mem
    rw [out,source] at changeMem
    exact changeMem
  have finalFrame : Frame initial t.mem := finalMem.symm ▸ ip.frame.portWrite entry
  have finalSaved : SavedFrame initial t.mem := finalMem.symm ▸ ip.saved.portWrite ip.frame entry
  have finalPC : t.pc = sitePC initial.pc 44 := done.returns.trans (site_edge _ 43 44 4#64 (by decide))
  have finalRead : t.mem.readBytes (portBuffer initial).base (portBuffer initial).size = portBytes initial := by
    rw [out,source] at readback
    exact readback
  have keep (r : BitVec 5) (ok : ¬(r=0#5 ∨ r=3#5 ∨ r=4#5)) :
      t.readReg64 (.gpr r) = u.readReg64 (.gpr r) :=
    Discv5.StoreBE.ARM64.kept_gpr keeps r ok
  have pointer : u.readReg64 (.gpr 19) = initial.readReg64 .x0 := ip.parentState
  have keyPtr : u.readReg64 (.gpr 21) = (udpKey initial v6).base := rfl
  have keyLen : u.readReg64 (.gpr 22) = BitVec.ofNat 64 (udpKey initial v6).size := rfl
  have valueLen : u.readReg64 (.gpr 23) = BitVec.ofNat 64 (portBuffer initial).size := by
    change BitVec.ofNat 64 (portWidth (x.readReg64 (.gpr 9)).toNat) = _
    rw [val]
    rfl
  have status : u.readReg64 (.gpr 24) = Discv5.EntrySet.ARM64.returnCode (afterAddress initial v6).1 := by
    change s.readReg64 (.gpr 24) ||| s.readReg64 .x0 = _
    rw [ip.statusRegister,BitVec.zero_or,ip.resultCode]
  have readable : s.mem.canRead (portBuffer initial).base (portBuffer initial).size = true := by
    rw [port_buffer_eq]
    change s.mem.canRead (piece (stack initial) 192 (portWidth (port initial).toNat)).base (portWidth (port initial).toNat) = true
    have same : ∀ j < portWidth (port initial).toNat,
        s.mem.cells ((piece (stack initial) 192 (portWidth (port initial).toNat)).base+BitVec.ofNat 64 j) =
        (spilled initial).cells ((piece (stack initial) 192 (portWidth (port initial).toNat)).base+BitVec.ofNat 64 j) := by
      intro j hj
      apply ip.upperStack
      have small : j < 2 := Nat.lt_of_lt_of_le hj (port_width_bounds _).2
      have shift : (piece (stack initial) 192 (portWidth (port initial).toNat)).base+BitVec.ofNat 64 j =
          (piece (stack initial) 96 112).base+BitVec.ofNat 64 (96+j) := by
        unfold piece
        simp only [BitVec.add_assoc,← BitVec.ofNat_add]
        rw [show 192+j = 96+(96+j) by omega]
      rw [shift]
      exact offset_in (piece_valid _ (stack_valid entry) (by change 96+112≤208; decide)
        (by change 96<208; decide)) (by change 96+j<112; omega)
    unfold Memory.canRead
    rw [Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ same,Discv5.ENREndpoint.ARM64.noLazy_same _ _ same]
    apply write_bytes_preserves_read
    apply read_piece _ _
    · change 192+portWidth (port initial).toNat≤208
      have := (port_width_bounds (port initial).toNat).2
      omega
    · exact entry.readGrant (stack initial) (by simp [readRegions])
  have path := begun.append (prefixRun.append called)
  have bound : events.length≤13 := by
    rw [store_trace_length done.retires,out]
    have := (port_width_bounds (port initial).toNat).2
    change 5*portWidth (port initial).toNat+3 ≤ 13
    omega
  refine ⟨t,events,?_,⟨⟨finalFrame.caller entry,live,finalPC⟩,finalFrame,finalSaved,sp.trans usp,finalMem,finalRead,
    finalMem.symm ▸ write_bytes_preserves_read _ _ _ _ _ ip.tableReadable,
    finalMem.symm ▸ write_bytes_preserves_read _ _ _ _ _ ip.stackReadable,
    finalMem.symm ▸ write_bytes_preserves_read _ _ _ _ _ readable,
    (keep 19 (by decide)).trans pointer,(keep 21 (by decide)).trans keyPtr,(keep 22 (by decide)).trans keyLen,
    (keep 23 (by decide)).trans valueLen,(keep 24 (by decide)).trans status⟩,bound,?_⟩
  · simpa only [List.append_assoc] using path
  · simpa only [out] using trace

end Discv5.SetEndpoint.ARM64
