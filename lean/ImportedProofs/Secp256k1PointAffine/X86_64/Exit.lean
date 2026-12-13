import ImportedProofs.Secp256k1PointAffine.X86_64.ExitFrame

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase savedOffset returnSlots popInstruction
  releaseFrame release_step restoredState restored_stack_and_link restored_register restored_live)
open Crypto.Poly1305.X86_64 (DataGrants caller_leave_execution)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted restore_grants)
open Crypto.P256.ModPow.X86_64 (checked_access)
open Crypto.X86_64 (Event platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X25519.Mul.X86_64 (publicEvents)

def returned (t : Cpu) : Cpu := execute leave t

structure ExitResult (s out : Cpu) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : out.ms = none

private theorem exit_stack {s t : Cpu} (ctx : ProductContext s t) :
    t.regs.get .rsp + 72#64 = (saveRegion s).base := by
  rw [ctx.stack, save_base, savedBase]
  bv_omega

private theorem exit_link {s t : Cpu} (ctx : ProductContext s t) :
    t.regs.get .rsp + 72#64 + 48#64 = s.regs.get .rsp := by
  rw [exit_stack ctx, save_base, savedBase, BitVec.sub_add_cancel]

private theorem pop_data {a : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (grants : Crypto.Kzg.FrMul.X86_64.DataGrants a (slots.map popInstruction ++ [returnInstr]) s) :
    DataGrants a (slots.map popInstruction ++ [returnInstr]) s := by
  induction slots generalizing s with
  | nil => exact grants
  | cons item rest ih => exact ⟨grants.1, ih _ grants.2⟩

private theorem release_grants {s t : Cpu} {a : Authority} (h : WrapperEntry s a)
    (ctx : ProductContext s t) : DataGrants a leave t := by
  change DataGrants a (⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ ::
    (returnSlots.map popInstruction ++ [returnInstr])) t
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ ctx.live]
  have saveRead := Readable.slice h.stackRead 256 48 (by change 304 ≤ 304; decide)
  have safe : ∀ r ∈ returnSlots, r.1 ≠ GPR.rsp := by decide +kernel
  apply pop_data
  refine restore_grants returnSlots (saveRegion s).base 0 (releaseFrame t 72 4) ctx.live ?_ safe (by decide) ?_
  · change (t.regs.set .rsp (t.regs.get .rsp + 72#64)).get .rsp = (saveRegion s).base + BitVec.ofNat 64 0
    rw [Regs.get_set_same, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, exit_stack ctx]
  · intro j _ aligned extent
    change j + 8 ≤ 56 at extent
    by_cases saved : j + 8 ≤ 48
    · exact checked_access false saveRead.extent saveRead.read _ _ saved
    · have onlyLink : j = 48 := by omega
      have addr : (saveRegion s).base + BitVec.ofNat 64 j = (callReturn s).base := by
        rw [onlyLink, save_base, savedBase, BitVec.sub_add_cancel]
        rfl
      rw [addr]
      have rights := checked_access false h.link.extent h.link.read 0 8 (by change 8 ≤ 8; decide)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using rights

attribute [local irreducible] afterPower ProductSite.out

theorem ProductSequence.exit {s : Cpu} {a : Authority} {h : WrapperEntry s a}
    {permissions : ScopedAuthority (scope s) a} {t : Cpu} (sequence : ProductSequence h permissions t) :
    ExitResult s (returned (afterYDecode t)) ∧ (returned (afterYDecode t)).mem = (afterYDecode t).mem := by
  let before := afterYDecode t
  let final := sequence.final
  have link := final.original_link h permissions
  have sp := final.common.ctx
  have canonicalLink : canonical (before.mem.readSize .q (before.regs.get .rsp + 72#64 + 48#64)) = true := by
    rw [exit_link sp, link]
    exact h.linkCanonical
  have form := caller_leave_execution before 72 4 sp.live canonicalLink
  unfold returned
  change ExitResult s (execute (Crypto.HMACSHA256.X86_64.returnCode 72 4) before) ∧
    (execute (Crypto.HMACSHA256.X86_64.returnCode 72 4) before).mem = before.mem
  rw [form]
  obtain ⟨stack, pc, memory⟩ := restored_stack_and_link before 72 4
  refine ⟨⟨?_, ?_, ?_, (restored_live _ _ _).trans sp.live⟩, memory⟩
  · rw [stack]
    change (afterYDecode t).regs.get .rsp + 72#64 + 56#64 = _
    rw [sp.stack]
    bv_omega
  · rw [pc]
    change (afterYDecode t).mem.readSize .q ((afterYDecode t).regs.get .rsp + 72#64 + 48#64) = _
    rw [exit_link sp, link]
  · intro i
    rw [restored_register]
    change (afterYDecode t).mem.readSize .q
      ((afterYDecode t).regs.get .rsp + 72#64 + BitVec.ofNat 64 (savedOffset i)) = _
    rw [exit_stack sp]
    exact sequence.saved_word i

theorem ProductSequence.exit_replay {s : Cpu} {a : Authority} {h : WrapperEntry s a}
    {permissions : ScopedAuthority (scope s) a} {t : Cpu} (sequence : ProductSequence h permissions t) :
    LinkedReplay (familyAt s.rip) a s
      (sequence.final.trace ++ publicEvents leave (afterYDecode t)) (returned (afterYDecode t)) := by
  let final := sequence.final
  have live := sequence.exit.1.live
  have pc : (afterYDecode t).rip = s.rip + BitVec.ofNat 64 0xa1 := sequence.yDecode.serial.pc
  have last := fragment_replay leave_checked pc (final.replay.keeps_code h.wrapperCode h.wrapper)
    h.wrapperCode (release_grants h final.common.ctx) live
  exact final.replay.append last

end Discv5.Imported.Secp256k1PointAffine.X86_64
