import Proofs.Discv5NodeAddARM64CommitFrame

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in write64_bytes wordBytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_perm)
open Discv5.EntrySet.ARM64 (piece within_piece)

set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

theorem CommitFrame.write {s : State} {i : Nat} {m : Memory} (frame : CommitFrame s i m)
    (r : Region) (valid : r.Valid) (writable : r=selectedRegion s i ∨ r=refreshLoan s)
    {off : Nat} (bytes : List (BitVec 8)) (fit : off+bytes.length≤r.size) :
    CommitFrame s i (m.writeBytes (r.base+BitVec.ofNat 64 off) bytes) := by
  apply frame.update (fun _ => writeBytes_perm _ _ _ _)
  intro a row timer
  apply writeBytes_outside
  intro inside
  have grant := within_piece r valid fit inside
  rcases writable with same | same
  · exact row (same ▸ grant)
  · exact timer (same ▸ grant)

def patchedPC (s : State) (m : Memory) (pc : Address) : State := (s.setMem m).setPC pc

theorem Cursor.storeWord {initial s : State} {i j : Site} (entry : Entry initial enr)
    (here : Cursor initial i s) (src dst : BitVec 5) (off : Address)
    (writable : s.mem.canWrite (s.readReg64 (.gpr dst)+off) 8 = true)
    (code : instructions[i.val]! = .str .X64 (.gpr src) (.Offset (.gpr dst) off))
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val))
    (loaded : ImageLoaded initial.pc
      (s.mem.write64 (s.readReg64 (.gpr dst)+off) (s.readReg64 (.gpr src)))) :
    let a := s.readReg64 (.gpr dst)+off
    let t := patchedPC s (s.mem.write64 a (s.readReg64 (.gpr src))) (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [.caller ⟨sitePC initial.pc i,none,some (a,8)⟩] t ∧
      Cursor initial j t := by
  let a := s.readReg64 (.gpr dst)+off
  let m := s.mem.write64 a (s.readReg64 (.gpr src))
  have effect : (program initial.pc).evalInst instructions[i.val]! s = patchedPC s m (sitePC initial.pc j) := by
    rw [code]
    change execInstWithSvc noSyscalls (.str .X64 (.gpr src) (.Offset (.gpr dst) off)) s = _
    simp [execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
      MemWidth.bytes,Memory.writeSized,writable,State.advancePC,State.setPC,State.setMem,patchedPC,m,a,
      here.pc,site_edge _ _ _ 4#64 edge]
  have observes := retire_inside entry i here.image here.running here.pc effect
  rw [code] at observes
  change Replay initial.pc (continuation initial) s [.caller ⟨s.pc,none,some (a,8)⟩] _ at observes
  rw [here.pc] at observes
  exact ⟨observes,⟨loaded,here.running,rfl⟩⟩

theorem Cursor.storeByte {initial s : State} {i j : Site} (entry : Entry initial enr)
    (here : Cursor initial i s) (src dst : BitVec 5) (off : Address)
    (writable : s.mem.canWrite (s.readReg64 (.gpr dst)+off) 1 = true)
    (code : instructions[i.val]! = .str .B8 (.gpr src) (.Offset (.gpr dst) off))
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val))
    (loaded : ImageLoaded initial.pc
      (s.mem.write8 (s.readReg64 (.gpr dst)+off) ((s.readReg64 (.gpr src)).truncate 8))) :
    let a := s.readReg64 (.gpr dst)+off
    let t := patchedPC s (s.mem.write8 a ((s.readReg64 (.gpr src)).truncate 8)) (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [.caller ⟨sitePC initial.pc i,none,some (a,1)⟩] t ∧
      Cursor initial j t := by
  let a := s.readReg64 (.gpr dst)+off
  let m := s.mem.write8 a ((s.readReg64 (.gpr src)).truncate 8)
  have effect : (program initial.pc).evalInst instructions[i.val]! s = patchedPC s m (sitePC initial.pc j) := by
    rw [code]
    change execInstWithSvc noSyscalls (.str .B8 (.gpr src) (.Offset (.gpr dst) off)) s = _
    simp [execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
      MemWidth.bytes,Memory.writeSized,writable,State.advancePC,State.setPC,State.setMem,patchedPC,m,a,
      here.pc,site_edge _ _ _ 4#64 edge]
  have observes := retire_inside entry i here.image here.running here.pc effect
  rw [code] at observes
  change Replay initial.pc (continuation initial) s [.caller ⟨s.pc,none,some (a,1)⟩] _ at observes
  rw [here.pc] at observes
  exact ⟨observes,⟨loaded,here.running,rfl⟩⟩

theorem CommitFrame.nodeWord {s : State} {i off : Nat} {m : Memory} (frame : CommitFrame s i m)
    (entry : Entry s enr) (fit : i<442) (span : off+8≤448) (x : Address) :
    CommitFrame s i (m.write64 (slotAddress (view s) i+BitVec.ofNat 64 off) x) := by
  rw [write64_bytes]
  exact frame.write (selectedRegion s i) (slot_region entry fit) (.inl rfl) (wordBytes x)
    span

theorem CommitFrame.nodeByte {s : State} {i off : Nat} {m : Memory} (frame : CommitFrame s i m)
    (entry : Entry s enr) (fit : i<442) (span : off+1≤448) (x : BitVec 8) :
    CommitFrame s i (m.write8 (slotAddress (view s) i+BitVec.ofNat 64 off) x) :=
  frame.write (selectedRegion s i) (slot_region entry fit) (.inl rfl) [x] span

theorem CommitFrame.refreshWord {s : State} {i : Nat} {m : Memory} (frame : CommitFrame s i m)
    (entry : Entry s enr) (x : Address) :
    CommitFrame s i (m.write64 (stateBase s+168#64) x) := by
  rw [write64_bytes]
  have saved := frame.write (refreshLoan s) (entry.writeValid _ (by simp [writeRegions])) (.inr rfl)
    (off:=0) (wordBytes x) (by change 0+(wordBytes x).length≤8; simp [wordBytes])
  change CommitFrame s i (m.writeBytes (stateBase s+168#64+0#64) (wordBytes x)) at saved
  rwa [BitVec.add_zero] at saved

theorem CommitFrame.loanWord {s : State} {i : Nat} {m : Memory} (frame : CommitFrame s i m)
    (entry : Entry s enr) (fit : i<442) {r : Region} (input : r ∈ readRegions s) (other : r ≠ stack s)
    (portable : r ∈ [scratch s,enrInput s,recordHeader s,recordPayload s,stack s] ++ codeRegions s)
    {off : Nat} (bound : off+8≤r.size) :
    m.read64 (piece r off 8).base = s.mem.read64 (piece r off 8).base := by
  apply Discv5.ENREndpoint.ARM64.read64_same
  intro j hj
  exact frame.protect entry fit (List.mem_append_left _ input) other portable
    (within_piece _ (entry.readValid r input) bound ⟨j,hj,rfl⟩)

theorem header_not_stack (s : State) : recordHeader s ≠ stack s := by
  intro same
  have sizes := congrArg Region.size same
  change 24=224 at sizes
  omega

theorem payload_not_stack {s : State} (entry : Entry s enr) : recordPayload s ≠ stack s := by
  intro same
  have contains := offset_in (stack_valid entry) (show 0<(stack s).size by change 0<224; decide)
  have overlap := entry.payloadSeparate
  rw [same] at overlap
  exact overlap _ contains contains

end Discv5.NodeAdd.ARM64
