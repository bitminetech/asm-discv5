import ImportedProofs.Secp256k1PublicKey.X86_64.Children
import ImportedProofs.Secp256k1PublicKey.X86_64.Rejection
import ImportedProofs.Secp256k1PublicKey.X86_64.Output

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView savedReg)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.HMACSHA256.X86_64 (return_run restoredState restored_stack_and_link
  restored_register restored_status restored_live frame_saved_word savedBase)
open Discv5.Imported.Secp256k1PublicKey.ARM64 (compressedAt)

structure SuccessReturnAdmission (base : Val) (a : Authority) (entry s : Cpu) : Prop where
  image : loaded instructions base s
  code : CodeAuthority instructions base a
  publishGrants : DataGrants a publish s
  leaveGrants : DataGrants a leave (execute publish s)
  target : canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true
  returnSlot : (publishedMemory s).readSize .q (entry.regs.get .rsp) =
    entry.mem.readSize .q (entry.regs.get .rsp)
  savedWords : ∀ i : Fin 6,
    (publishedMemory s).readSize .q (savedBase entry + BitVec.ofNat 64 (8 * (5 - i.val))) =
      (saveState entry).mem.readSize .q (savedBase entry + BitVec.ofNat 64 (8 * (5 - i.val)))
  xKept : readLimbs (taggedMemory s) (s.regs.get .rsp + 224#64) = readLimbs s.mem (s.regs.get .rsp + 224#64)

structure ReturnedSuccess (initial t : Cpu) (d : Nat) : Prop where
  status : t.regs.get .rax = 0#64
  pc : t.rip = initial.mem.readSize .q (initial.regs.get .rsp)
  stack : t.regs.get .rsp = initial.regs.get .rsp + 8#64
  live : t.ms = none
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = initial.regs.get (savedReg i)
  output : Matches d (.valid (compressedAt (byteView t.mem) (initial.regs.get .rsi)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem success_return_traced {base : Val} {initial caller s : Cpu} {a : Authority} {d : Nat}
    (call : ChildResult base caller s d)
    (stack : caller.regs.get .rsp = initial.regs.get .rsp - 344#64)
    (output : caller.regs.get .rbp = initial.regs.get .rsi)
    (admitted : SuccessReturnAdmission base a initial s) :
    ∃ events t, LinkedReplay (familyAt base) a s events t ∧ events.length = 29 ∧
      ReturnedSuccess initial t d ∧
      events = publicEvents publish s ++ publicEvents leave (execute publish s) := by
  let p := execute publish s
  let t := execute leave p
  have published := publish_effect s call.live
  have pPC : p.rip = base + 0x186#64 := by rw [show p.rip = _ from published.pc, call.pc]; simp [BitVec.add_assoc]
  have save : p.regs.get .rsp + 296#64 = savedBase initial := by
    rw [show p.regs.get .rsp = _ from published.stack, call.stack, stack]
    unfold savedBase
    bv_omega
  have linkSlot : savedBase initial + 48#64 = initial.regs.get .rsp := by unfold savedBase; bv_omega
  have target : canonical (p.mem.readSize .q (p.regs.get .rsp + 296#64 + 48#64)) = true := by
    rw [show p.mem = _ from published.memory, save, linkSlot, admitted.returnSlot]
    exact admitted.target
  have native : t = restoredState p 296#64 7 := return_run p 296 7 published.live target
  have tLive : t.ms = none := by rw [native, restored_live]; exact published.live
  obtain ⟨writes, writtenCount⟩ := wrapper_fragment_traced preparations_checked.2.2.2.2.1
    call.pc admitted.image admitted.code admitted.publishGrants published.live
  obtain ⟨returned, leaveCount⟩ := wrapper_fragment_traced leave_checked pPC
    (writes.keeps_code admitted.code admitted.image) admitted.code admitted.leaveGrants tLive
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link p 296 7
  change (restoredState p 296#64 7).regs.get .rsp = _ at sp
  change (restoredState p 296#64 7).mem = p.mem at memory
  change (restoredState p 296#64 7).rip = p.mem.readSize .q (p.regs.get .rsp + 296#64 + 48#64) at pc
  refine ⟨_, t, writes.append returned, ?_, ?_, rfl⟩
  · simp only [List.length_append, writtenCount, leaveCount]
    decide +kernel
  refine ⟨?_, ?_, ?_, tLive, ?_, ?_⟩
  · rw [native, restored_status, published.status]
  · rw [native, pc, show p.mem = _ from published.memory, save, linkSlot, admitted.returnSlot]
  · rw [native, sp, show p.regs.get .rsp = _ from published.stack, call.stack, stack]
    bv_omega
  · intro i
    rw [native, restored_register p 296#64 7 i, show p.mem = _ from published.memory, save, admitted.savedWords]
    exact frame_saved_word .finish initial i
  · rw [native, memory, show p.mem = _ from published.memory, ← output, ← call.output,
      published_bytes s admitted.xKept]
    exact call.point

theorem success_return {base : Val} {initial caller s : Cpu} {a : Authority} {d : Nat}
    (call : ChildResult base caller s d)
    (stack : caller.regs.get .rsp = initial.regs.get .rsp - 344#64)
    (output : caller.regs.get .rbp = initial.regs.get .rsi)
    (admitted : SuccessReturnAdmission base a initial s) :
    ∃ events t, LinkedReplay (familyAt base) a s events t ∧ events.length = 29 ∧
      ReturnedSuccess initial t d := by
  obtain ⟨events, out, run, count, result, _⟩ := success_return_traced call stack output admitted
  exact ⟨events, out, run, count, result⟩

end Discv5.Imported.Secp256k1PublicKey.X86_64
