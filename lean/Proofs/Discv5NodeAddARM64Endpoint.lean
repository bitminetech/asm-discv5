import Models.Discv5NodeAddARM64Contract
import Proofs.Discv5NodeAddARM64Scalar
import Proofs.Discv5NodeAddARM64Restore
import Proofs.Discv5NodeAddEthLib
import Proofs.Discv5ENREndpointARM64Memory
import Proofs.Discv5EntrySetARM64Loans

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Bucket.ARM64 (offset_in read32_agrees write_bytes_preserves_read)
open Discv5.EntrySet.ARM64 (piece piece_valid read_piece)

set_option maxRecDepth 9000
set_option maxHeartbeats 1800000

theorem StackFrame.exec {s : State} {m : Memory} (frame : StackFrame s m) (addr : Address) (width : Nat) :
    m.canExec addr width = s.mem.canExec addr width := by
  unfold Memory.canExec
  induction width generalizing addr with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm,frame.perms,ih]

theorem StackFrame.enrCode {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr) :
    Discv5.ENREndpoint.ARM64.ImageLoaded (childPC s.pc .endpoint) m := by
  intro i
  obtain ⟨aligned, exec, word⟩ := entry.enrImage i
  refine ⟨aligned,(frame.exec _ _).trans exec,?_⟩
  apply (read32_agrees (before:=s.mem) ?_).trans word
  intro j hj
  apply frame.outside
  intro hit
  have cd : childCode s .endpoint ∈ codeRegions s := by simp [codeRegions]
  have different : childCode s .endpoint ≠ stack s := by
    intro eq
    have w := congrArg Region.size eq
    change 124=224 at w
    omega
  have fit : 4*i.val+j < (childCode s .endpoint).size := by
    change 4*i.val+j<124
    have := i.isLt
    omega
  have there := offset_in (entry.textValid _ cd) fit
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at there
  exact entry.stackSeparate _ (List.mem_append_right _ cd) different _ hit there

theorem enr_stack_apart {s : State} (entry : Entry s enr) : (stack s).Disjoint (enrInput s) := by
  apply entry.stackSeparate (enrInput s) (by simp [readRegions])
  intro eq
  have n := congrArg Region.size eq
  change 128=224 at n
  omega

theorem StackFrame.enrCells {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr)
    {off width : Nat} (fit : off+width≤128) {i : Nat} (inside : i<width) :
    m.cells (enrBase s+BitVec.ofNat 64 off+BitVec.ofNat 64 i) =
      s.mem.cells (enrBase s+BitVec.ofNat 64 off+BitVec.ofNat 64 i) := by
  apply frame.outside
  intro hs
  apply enr_stack_apart entry _ hs
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact offset_in (entry.readValid (enrInput s) (by simp [readRegions])) (by change off+i<128; omega)

theorem StackFrame.enrFields {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr) :
    Discv5.ENREndpoint.ARM64.fields m (enrBase s) = Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s) := by
  have word (off : Nat) (fit : off+8≤128) :
      m.read64 (enrBase s+BitVec.ofNat 64 off) = s.mem.read64 (enrBase s+BitVec.ofNat 64 off) :=
    Discv5.ENREndpoint.ARM64.read64_same _ (fun _ hi => frame.enrCells entry fit hi)
  have short : m.read32 (enrBase s+80#64) = s.mem.read32 (enrBase s+80#64) :=
    Discv5.ENREndpoint.ARM64.read32_same _ (fun _ hi => frame.enrCells entry (off:=80) (by decide) hi)
  unfold Discv5.ENREndpoint.ARM64.fields
  have a : m.read64 (enrBase s+120) = s.mem.read64 (enrBase s+120) := word 120 (by decide)
  have b : m.read64 (enrBase s+88) = s.mem.read64 (enrBase s+88) := word 88 (by decide)
  have c : m.read64 (enrBase s+96) = s.mem.read64 (enrBase s+96) := word 96 (by decide)
  have d : m.read64 (enrBase s+104) = s.mem.read64 (enrBase s+104) := word 104 (by decide)
  have e : m.read64 (enrBase s+112) = s.mem.read64 (enrBase s+112) := word 112 (by decide)
  have low : m.read32 (enrBase s+80) = s.mem.read32 (enrBase s+80) := short
  rw [a,b,c,d,e,low]

def endpointSpill (s : State) : Region := ⟨endpointBase s,32⟩

theorem endpoint_spill_eq (s : State) : endpointSpill s = piece (stack s) 192 32 := by
  unfold endpointSpill endpointBase piece
  rw [local_base,BitVec.add_assoc]
  rfl

theorem endpoint_spill_valid {s : State} (entry : Entry s enr) : (endpointSpill s).Valid := by
  rw [endpoint_spill_eq]
  exact piece_valid _ (stack_valid entry) (by change 192+32≤224; decide) (by change 192<224; decide)

theorem endpoint_in_stack {s : State} (entry : Entry s enr) {addr : Address}
    (written : (endpointSpill s).Contains addr) : (stack s).Contains addr := by
  rw [endpoint_spill_eq] at written
  have total := stack_valid entry
  change (stack s).base.toNat+224≤2^64 at total
  change ((stack s).base+BitVec.ofNat 64 192).toNat ≤ addr.toNat ∧
    addr.toNat < ((stack s).base+BitVec.ofNat 64 192).toNat+32 at written
  rw [BitVec.toNat_add,show (BitVec.ofNat 64 192).toNat = 192 from rfl,
    Nat.mod_eq_of_lt (by omega : (stack s).base.toNat+192<2^64)] at written
  change (stack s).base.toNat ≤ addr.toNat ∧ addr.toNat < (stack s).base.toNat+224
  omega

theorem endpoint_setup {s : State} (entry : Entry s enr) :
    Replay s.pc (continuation s) (pushed s 6) ([7,8,9,10,11,12].map (marked s)) (endpointLinked s) := by
  have frame := spilled_frame entry 6 (by decide)
  have start : Cursor s 7 (pushed s 6) := ⟨frame.loaded entry,entry.running,rfl⟩
  obtain ⟨a,ca⟩ := start.move (j:=8) entry 28 0 (by decide) rfl (by decide)
  obtain ⟨b,cb⟩ := ca.move (j:=9) entry 19 1 (by decide) rfl (by decide)
  obtain ⟨c,cc⟩ := cb.move (j:=10) entry 20 2 (by decide) rfl (by decide)
  obtain ⟨d,cd⟩ := cc.move (j:=11) entry 0 19 (by decide) rfl (by decide)
  obtain ⟨e,ce⟩ := cd.add (j:=12) entry 1 .sp 96 rfl (by decide)
  have target := (call_destination s.pc (i:=12) (callee:=.endpoint) (delta:=-2160#64) (by decide)).2.2
  have call := ce.link entry (-2160#64) _ rfl target
  exact a.append (b.append (c.append (d.append (e.append call))))

theorem endpoint_entry {s : State} (entry : Entry s enr) :
    Discv5.ENREndpoint.ARM64.Entry (endpointLinked s) := by
  let u := endpointLinked s
  have frame : StackFrame s u.mem := spilled_frame entry 6 (by decide)
  have ep : Discv5.ENREndpoint.ARM64.output u = endpointSpill s := rfl
  have txt : Discv5.ENREndpoint.ARM64.code u = childCode s .endpoint := rfl
  have ld : Discv5.ENREndpoint.ARM64.input u = piece (enrInput s) 80 48 := rfl
  have code : childCode s .endpoint ∈ codeRegions s := by simp [codeRegions]
  have ulink : Discv5.ENREndpoint.ARM64.link u = sitePC s.pc 13 := site_edge _ 12 13 4#64 (by decide)
  refine ⟨frame.enrCode entry,entry.running,txt.symm ▸ entry.textValid _ code,
    entry.readValid (enrInput s) (by simp [readRegions]),ep.symm ▸ endpoint_spill_valid entry,?_,?_,?_,?_,
    local_aligned entry,?_,?_,?_⟩
  · rw [ld]
    have read := read_piece s.mem (enrInput s) (off:=80) (width:=48)
      (by change 80+48≤128; decide) (entry.readGrant (enrInput s) (by simp [readRegions]))
    exact write_bytes_preserves_read _ _ _ _ _ read
  · rw [ep]
    exact frame.writable entry 96 32 (by decide)
  · rw [ld,ep]
    intro addr hr hw
    apply enr_stack_apart entry addr (endpoint_in_stack entry hw)
    have val := entry.readValid (enrInput s) (by simp [readRegions])
    change (enrBase s).toNat+128 ≤ 2^64 at val
    change (enrBase s+BitVec.ofNat 64 80).toNat ≤ addr.toNat ∧
      addr.toNat < (enrBase s+BitVec.ofNat 64 80).toNat+48 at hr
    rw [BitVec.toNat_add,show (BitVec.ofNat 64 80).toNat = 80 from rfl,
      Nat.mod_eq_of_lt (by omega : (enrBase s).toNat+80<2^64)] at hr
    change (enrBase s).toNat ≤ addr.toNat ∧ addr.toNat < (enrBase s).toNat+128
    omega
  · rw [txt,ep]
    intro addr htext hwrite
    have distinct : childCode s .endpoint ≠ stack s := by
      intro eq
      have width := congrArg Region.size eq
      change 124=224 at width
      omega
    exact entry.stackSeparate _ (List.mem_append_right _ code) distinct addr (endpoint_in_stack entry hwrite) htext
  · rw [ulink]
    exact (entry.ownImage 13).1
  · rw [ulink,frame.exec]
    exact (entry.ownImage 13).2.1
  · rw [txt,ulink]
    intro within
    have bottom := entry.below
    have extent : s.pc.toNat+444≤2^64 := entry.textValid (callerCode s) (by simp [codeRegions])
    have after : (sitePC s.pc 13).toNat = s.pc.toNat+52 := by
      change (s.pc+52#64).toNat = _
      rw [BitVec.toNat_add,show (52#64).toNat = 52 from rfl,Nat.mod_eq_of_lt (by omega)]
    change (s.pc-2112#64).toNat ≤ _ ∧ (sitePC s.pc 13).toNat < (s.pc-2112#64).toNat+124 at within
    rw [after,BitVec.toNat_sub_of_le (by change 2112≤s.pc.toNat; omega)] at within
    change s.pc.toNat-2112 ≤ _ ∧ s.pc.toNat+52 < s.pc.toNat-2112+124 at within
    omega

end Discv5.NodeAdd.ARM64
