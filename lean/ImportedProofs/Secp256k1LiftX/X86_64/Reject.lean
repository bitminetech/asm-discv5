import ImportedProofs.Secp256k1LiftX.X86_64.Frame
import ImportedProofs.Secp256k1LiftX.X86_64.Coordinate

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (enteredFrame frame_saved_memory frame_saved_outside frame_saved_word
  pushedMemory savedBase savedOffset restored_stack_and_link restored_register restored_status restored_live)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.X86_64 (savedReg)

def returnPC (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rsp)

def tagByte (s : Cpu) : BitVec 8 := s.mem.read (s.regs.get .rsi)

theorem pushed_outside (s : Cpu) (p : Val) (away : 48 ≤ (p - savedBase s).toNat) :
    (pushedMemory s 6).read p = s.mem.read p := by
  rw [← frame_saved_memory .entry]
  exact frame_saved_outside .entry s p away

theorem saved_value (s : Cpu) (i : Fin 6) :
    (pushedMemory s 6).readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i) := by
  rw [← frame_saved_memory .entry]
  exact frame_saved_word .entry s i

structure Returned (s body out : Cpu) : Prop where
  pc : out.rip = returnPC s
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  status : out.regs.get .rax = body.regs.get .rax
  memory : out.mem = body.mem
  live : out.ms = none

attribute [local irreducible] Crypto.HMACSHA256.X86_64.restoredState

set_option maxHeartbeats 1600000 in
theorem leave_effect (s body : Cpu) (live : body.ms = none) (target : canonical (returnPC s) = true)
    (stack : body.regs.get .rsp = s.regs.get .rsp - 248#64)
    (link : body.mem.readSize .q (s.regs.get .rsp) = returnPC s)
    (saved : ∀ i : Fin 6, body.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i)) : Returned s body (execute leaveCode body) := by
  have top : body.regs.get .rsp + 200#64 + 48#64 = s.regs.get .rsp := by rw [stack]; bv_omega
  have writable : canonical (body.mem.readSize .q (body.regs.get .rsp + 200#64 + 48#64)) = true := by
    rw [top, link]
    exact target
  rw [leaveCode, caller_leave_execution _ _ _ live writable]
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link body 200#64 7
  refine ⟨?_, ?_, ?_, restored_status _ _ _, memory, (restored_live _ _ _).trans live⟩
  · exact pc.trans ((congrArg (body.mem.readSize .q) top).trans link)
  · rw [sp, stack]
    bv_omega
  · intro i
    have address : body.regs.get .rsp + 200#64 + BitVec.ofNat 64 (savedOffset i) =
        savedBase s + BitVec.ofNat 64 (savedOffset i) := by
      rw [stack, savedBase]
      bv_omega
    exact (restored_register body 200#64 7 i).trans
      ((congrArg (body.mem.readSize .q) address).trans (saved i))

theorem saved_return (s : Cpu) :
    (pushedMemory s 6).readSize .q (s.regs.get .rsp) = returnPC s := by
  unfold returnPC Mem.readSize
  apply Mem.readN_congr
  intro i inside
  apply pushed_outside
  rw [savedBase]
  have octet : i < 8 := inside
  have addr : s.regs.get .rsp + BitVec.ofNat 64 i - (s.regs.get .rsp - 48#64) =
      BitVec.ofNat 64 (i + 48) := by rw [BitVec.ofNat_add]; bv_omega
  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + 48 < 2 ^ 64)]
  omega

def tagged (s : Cpu) := execute tagCode (execute enterCode s)

structure Rejected (s out : Cpu) : Prop where
  pc : out.rip = returnPC s
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  result : out.regs.get .rax = 5#64
  memory : out.mem = pushedMemory s 6
  live : out.ms = none

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
/-- The malformed-tag branch reaches the decoded epilogue and returns the
    status with only the prologue's writes to the caller's stack. -/
theorem invalid_tag (s : Cpu) (live : s.ms = none) (target : canonical (returnPC s) = true)
    (near : canonical (s.rip + 0x234#64) = true)
    (inputSeparate : 48 ≤ (s.regs.get .rsi - savedBase s).toNat)
    (invalid : ¬ recognizedTag (tagByte s)) :
    (tagged s).rip = s.rip + 0x234#64 ∧ Rejected s (execute leaveCode (tagged s)) := by
  let entered := execute enterCode s
  have before := enter_effect s live
  have branch : canonical (entered.rip + 529#64) = true := by
    rw [show entered.rip = _ from before.pc, BitVec.add_assoc]
    exact near
  have selected := tag_dispatch entered before.live branch
  have octet : (entered.mem.readSize .b (entered.regs.get .rbp)).setWidth 8 = tagByte s := by
    rw [show entered.mem = _ from before.memory, show entered.regs.get .rbp = _ from before.input,
      byte_size, show (((pushedMemory s 6).read (s.regs.get .rsi)).zeroExtend 64).setWidth 8 =
        (pushedMemory s 6).read (s.regs.get .rsi) by bv_omega]
    exact pushed_outside s _ inputSeparate
  obtain ⟨pc, _, status, sp, mem, alive⟩ := selected
  have atExit : (tagged s).rip = s.rip + 0x234#64 := by
    unfold tagged
    rw [pc, octet, if_neg invalid, show entered.rip = _ from before.pc, BitVec.add_assoc]
    rfl
  have savedMem : (tagged s).mem = pushedMemory s 6 := mem.trans before.memory
  have done := leave_effect s (tagged s) alive target (sp.trans before.stack)
    ((congrArg (fun m => m.readSize .q (s.regs.get .rsp)) savedMem).trans (saved_return s))
    (fun i => (congrArg (fun m => m.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i))) savedMem).trans
      (saved_value s i))
  exact ⟨atExit, done.pc, done.stack, done.registers, done.status.trans (status.trans before.status),
    done.memory.trans savedMem, done.live⟩

def checked (s : Cpu) := execute coordinateCode (tagged s)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 12000 in
/-- A recognized tag and out-of-range coordinate branch to the shared epilogue. -/
theorem invalid_range (s : Cpu) (live : s.ms = none) (target : canonical (returnPC s) = true)
    (near : canonical (s.rip + 0x234#64) = true)
    (inputSeparate : 48 ≤ (s.regs.get .rsi - savedBase s).toNat)
    (recognized : recognizedTag (tagByte s))
    (outside : (Crypto.P256.PointLoad.X86_64.modulusWordsAt (tagged s)).value ≤
      (Crypto.Kzg.FrFromDigest.digestWords (Crypto.X86_64.byteView (tagged s).mem)
        ((tagged s).regs.get .rbp + 1#64)).value) :
    (tagged s).rip = s.rip + 0x36#64 ∧ (checked s).rip = s.rip + 0x234#64 ∧
      Rejected s (execute leaveCode (checked s)) := by
  let entered := execute enterCode s
  have entry := enter_effect s live
  have firstBranch : canonical (entered.rip + 529#64) = true := by
    rw [show entered.rip = _ from entry.pc, BitVec.add_assoc]
    exact near
  obtain ⟨loc, _, _, stack, memory, running⟩ := tag_dispatch entered entry.live firstBranch
  have octet : (entered.mem.readSize .b (entered.regs.get .rbp)).setWidth 8 = tagByte s := by
    rw [show entered.mem = _ from entry.memory, show entered.regs.get .rbp = _ from entry.input,
      byte_size, show (((pushedMemory s 6).read (s.regs.get .rsi)).zeroExtend 64).setWidth 8 =
        (pushedMemory s 6).read (s.regs.get .rsi) by bv_omega]
    exact pushed_outside s _ inputSeparate
  have afterTag : (tagged s).rip = s.rip + 0x36#64 := by
    unfold tagged
    rw [loc, octet, if_pos recognized, show entered.rip = _ from entry.pc, BitVec.add_assoc]
    rfl
  have secondBranch : canonical ((tagged s).rip + 510#64) = true := by
    rw [afterTag, BitVec.add_assoc]
    exact near
  obtain ⟨decision, _, scanMem, status, scanSP, _, _, _, scanLive⟩ :=
    coordinate_dispatch (tagged s) running secondBranch
  have atExit : (checked s).rip = s.rip + 0x234#64 := by
    unfold checked
    rw [decision, if_neg (Nat.not_lt.mpr outside), afterTag, BitVec.add_assoc]
    rfl
  have savedMem : (checked s).mem = pushedMemory s 6 := scanMem.trans (memory.trans entry.memory)
  have done := leave_effect s (checked s) scanLive target (scanSP.trans (stack.trans entry.stack))
    ((congrArg (fun m => m.readSize .q (s.regs.get .rsp)) savedMem).trans (saved_return s))
    (fun i => (congrArg (fun m => m.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i))) savedMem).trans
      (saved_value s i))
  exact ⟨afterTag, atExit, done.pc, done.stack, done.registers, done.status.trans status,
    done.memory.trans savedMem, done.live⟩

end Discv5.Imported.Secp256k1LiftX.X86_64
