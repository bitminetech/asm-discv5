import Proofs.Discv5NodeAddRISCV64PayloadPrepare
import Proofs.Discv5NodeAddRISCV64Return

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def payloadOutput (p : Placement) (s : Machine) (i : Nat) : Region :=
  ⟨slotAddress (tableView p s) i + 144#64,recordLength p s⟩

theorem payload_loans {p : Placement} {s : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (fit : i < 442) :
    (payloadOutput p s i).Valid ∧
    (∀ a, (payloadOutput p s i).Contains a → (tableLoan p s).Contains a) ∧
    (recordPayload p s).Disjoint (payloadOutput p s i) ∧
    (childCode base .copy).Disjoint (payloadOutput p s i) := by
  obtain ⟨valid,_,_,inside⟩ := slot_region entry fit
  have cap := entry.recordBound.2
  have part : (payloadOutput p s i).Valid ∧ ∀ a, (payloadOutput p s i).Contains a →
      (⟨slotAddress (tableView p s) i,448⟩ : Region).Contains a := by
    apply subregion valid (off := 144) (length := recordLength p s)
    · change 144 + recordLength p s ≤ 448
      omega
    · change 144 < 448
      decide
  have within a h := inside a (part.2 a h)
  refine ⟨part.1,within,?_,?_⟩
  · intro a read out
    exact entry.outputApart (tableLoan p s) (by simp) (recordPayload p s) (by simp) a (within a out) read
  · intro a code out
    exact entry.outputApart (tableLoan p s) (by simp) (childCode base .copy) (by simp [codeRegions]) a (within a out) code

def recordPayloadTrace (base dest record source : Address) (count : Nat) : List Discv5.Bucket.RISCV64.Access :=
  payloadPrepareTrace base record ++
    (Discv5.Copy.RISCV64.publicTrace (childPC base .copy) count (dest + 144#64) source).map copyAccess

theorem payload_copy {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t) (fit : i < 442)
    (pc : t.regs.get? .PC = some (base + 306#64))
    (slot : t.regs.get? .x19 = some (slotAddress (tableView p s) i))
    (inputReg : t.regs.get? .x18 = some (recordBase s))
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (len : t.regs.get? .x12 = some (BitVec.ofNat 64 (recordLength p s))) :
    ∃ v trace, Replay base (continuation s) t trace v ∧ trace.length ≤ 2106 ∧ Frame p s v ∧
      v.regs.get? .PC = some (resumePC base 318) ∧
      (∀ j < recordLength p s, (view p v).byteAt ((payloadOutput p s i).base + BitVec.ofNat 64 j) =
        (view p s).byteAt (payloadBase p s + BitVec.ofNat 64 j)) ∧
      (∀ physical, (∀ j < recordLength p s, physical ≠ (p.physical ((payloadOutput p s i).base + BitVec.ofNat 64 j)).toNat) →
        v.mem[physical]? = t.mem[physical]?) ∧
      v.regs.get? .x2 = some (localStack s).base ∧ v.regs.get? .x19 = some (slotAddress (tableView p s) i) ∧
      (SafeReplay p s base t trace v ∧ PeerReplay p s base t trace v) ∧
      trace = recordPayloadTrace base (slotAddress (tableView p s) i) (recordBase s) (payloadBase p s) (recordLength p s) := by
  obtain ⟨u,_,setup,setupLen,ready,child,ra,ptr,source,length,memory,fixed,setupCert,prepTrace⟩ :=
    payload_prepared entry frame sp pc slot inputReg len
  have lengthNat : (BitVec.ofNat 64 (recordLength p s)).toNat = recordLength p s := by
    have bound := entry.recordBound.2
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have output : Discv5.Copy.RISCV64.output u = payloadOutput p s i := by
    unfold Discv5.Copy.RISCV64.output Discv5.Copy.RISCV64.pointer Discv5.Copy.RISCV64.count payloadOutput
    rw [ptr,length]
    change _ = _
    simp only [Option.getD_some,lengthNat]
  have input : Discv5.Copy.RISCV64.input u = recordPayload p s := by
    unfold Discv5.Copy.RISCV64.input Discv5.Copy.RISCV64.sourcePointer Discv5.Copy.RISCV64.count recordPayload
    rw [source,length]
    change _ = _
    simp only [Option.getD_some,lengthNat]
  obtain ⟨outValid,table,apart,codeApart⟩ := payload_loans entry fit
  have inValid := entry.readValid (recordPayload p s) (by simp [readRegions])
  have outputGrant (a : Address) (inOutput : (Discv5.Copy.RISCV64.output u).Contains a) : Writable p s a :=
    ⟨tableLoan p s,by simp [writeRegions],table a (output ▸ inOutput)⟩
  have inputGrant (a : Address) (inInput : (Discv5.Copy.RISCV64.input u).Contains a) : Readable p s a :=
    ⟨recordPayload p s,by simp [readRegions],input ▸ inInput⟩
  rw [← output] at outValid apart codeApart
  rw [← input] at inValid apart
  have readyEntry := copy_entry entry ready child ra (by decide) (by decide)
    ((fixed .x2 (by simp)).trans sp)
    (show u.regs.get? .x10 = some (Discv5.Copy.RISCV64.pointer u) by rw [Discv5.Copy.RISCV64.pointer,ptr]; rfl)
    (show u.regs.get? .x11 = some (Discv5.Copy.RISCV64.sourcePointer u) by rw [Discv5.Copy.RISCV64.sourcePointer,source]; rfl)
    (show u.regs.get? .x12 = some (Discv5.Copy.RISCV64.count u) by rw [Discv5.Copy.RISCV64.count,length]; rfl)
    inValid outValid inputGrant outputGrant apart codeApart
  obtain ⟨v,_,copied,after,childLength,ret,kept,bytes,outside,certificate,copyTrace⟩ :=
    copy_run entry ready readyEntry ra ((fixed .x2 (by simp)).trans sp) inputGrant outputGrant
  have sourceEq : Discv5.Copy.RISCV64.sourcePointer u = payloadBase p s := by
    rw [Discv5.Copy.RISCV64.sourcePointer,source]; rfl
  refine ⟨v,_,setup.append copied,?_,after,ret,?_,?_,
    (kept.protectedRegisters .x2 rfl).trans ((fixed .x2 (by simp)).trans sp),
    (kept.protectedRegisters .x19 rfl).trans ((fixed .x19 (by simp)).trans slot),
    ⟨setupCert.1.append certificate.1,setupCert.2.append certificate.2⟩,?_⟩
  · rw [List.length_append,setupLen,childLength,output]
    change 4 + (7 * recordLength p s + 2) ≤ 2106
    have bound := entry.recordBound.2
    omega
  · intro j width
    have copiedBytes := copy_bytes bytes j (show j < (Discv5.Copy.RISCV64.output u).size by rw [output]; exact width)
    rw [show Discv5.Copy.RISCV64.pointer u = (Discv5.Copy.RISCV64.output u).base from rfl,output,sourceEq] at copiedBytes
    refine copiedBytes.trans (input_unchanged entry ready (r := recordPayload p s) (by simp) ?_)
    exact offset_in_region (entry.readValid (recordPayload p s) (by simp [readRegions])) width
  · intro physical denied
    refine (outside physical ?_).trans (by rw [memory])
    rintro ⟨j,width,aliases⟩
    rw [show Discv5.Copy.RISCV64.pointer u = (Discv5.Copy.RISCV64.output u).base from rfl,output] at aliases
    rw [output] at width
    exact denied j width aliases

  · unfold recordPayloadTrace
    rw [prepTrace,copyTrace,sourceEq]
    change _ ++ (Discv5.Copy.RISCV64.publicTrace _ (Discv5.Copy.RISCV64.output u).size
      (Discv5.Copy.RISCV64.output u).base (payloadBase p s)).map copyAccess = _
    rw [output]
    rfl

private def returnSlot : SiteIndex := ⟨109,by decide⟩

def slotReturnTrace (s t : Machine) (base slot : Address) : List Discv5.Bucket.RISCV64.Access :=
  quietEvent base returnSlot :: nodeAddReturnTrace s (registerStep base returnSlot t (.Regidx 10) slot) base

theorem slot_return {p : Placement} {s t : Machine} {base slot : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (resumePC base 318)) (address : t.regs.get? .x19 = some slot)
    (sp : t.regs.get? .x2 = some (localStack s).base) (saved : SavedImage p s t) :
    ∃ final trace, Replay base (continuation s) t trace final ∧ trace.length = 16 ∧ Frame p s final ∧
      final.regs.get? .PC = some (continuation s) ∧ final.regs.get? .x10 = some slot ∧
      final.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr final i = Discv5.Bucket.RISCV64.savedGpr s i) ∧
      final.mem = t.mem ∧
      (SafeReplay p s base t trace final ∧ PeerReplay p s base t trace final) ∧
      trace = slotReturnTrace s t base slot := by
  let u := registerStep base returnSlot t (.Regidx 10) slot
  have move := move_register entry frame returnSlot pc (.Regidx 19) (.Regidx 10) slot rfl address
  have ready : Frame p s u := register_frame frame _ _ (by decide)
  have atExit : u.regs.get? .PC = some (restorePC base 0) := by
    apply (register_pc _ _ _ _ _).trans
    apply congrArg some
    change base + 322#64 + 2#64 = base + 324#64
    rw [BitVec.add_assoc]; rfl
  have uSP : u.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have uSlot : u.regs.get? .x10 = some slot := by
    change (put (put (put t .nextPC _) .x10 _) .PC _).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have uSaved : SavedImage p s u := by
    show ∀ i < 13, mappedBytes (view p u) (savedSlot s i) 8 = snapshot s i
    have same : view p u = view p t := by unfold view; rw [register_memory]
    rw [same]
    exact saved
  obtain ⟨final,_,tail,tailLen,finish,ret,result,stack,regs,memory,cert,exactTrace⟩ := exit_node_add_exact entry ready atExit uSP uSaved
  exact ⟨final,_,.next (caller_running entry returnSlot pc) move tail,by simp only [List.length_cons,tailLen],finish,ret,result.trans uSlot,
    stack,regs,memory.trans (register_memory _ _ _ _ _),
    ⟨SafeReplay.callerLocal entry returnSlot frame sp pc rfl rfl move cert.1,
    PeerReplay.callerLocal entry returnSlot frame pc rfl rfl move cert.2⟩,by rw [exactTrace]; rfl⟩

end Discv5.NodeAdd.RISCV64
