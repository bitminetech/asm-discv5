import ImportedProofs.Secp256k1Decompress.X86_64.PublishPath
import ImportedProofs.Secp256k1Decompress.Publication

namespace Discv5.Imported.Secp256k1Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase savedOffset)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open Crypto.X86_64 (Event byteView byteView_read byteView_read64 savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Secp256k1LiftX (ProjectivePoint liftX)
open Secp256k1LiftX.X86_64 (returnPC)

structure Published (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 137#64
  sp : t.regs.get .rsp = s.regs.get .rsp
  target : t.regs.get .rbp = s.regs.get .rbp
  live : t.ms = none
  status : t.regs.get .rax = 0#64
  memory : byteView t.mem =
    let first := writeCoordinate (byteView s.mem) (s.regs.get .rsp + 96#64) (s.regs.get .rbp)
    writeCoordinate first (s.regs.get .rsp + 128#64) (s.regs.get .rbp + 32#64)

private theorem succeeded (s : Cpu) (live : s.ms = none) : step succeed s =
    {s with regs := s.regs.set .rax 0#64, rip := s.rip + 5#64} := by
  simp [succeed, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Value.writeView,
    Value.trunc]

private theorem serialize_memory {s t : Cpu} {src dst len : Nat}
    (result : PublishedCoordinate s t src dst len) :
    byteView t.mem = writeCoordinate (byteView s.mem) (s.regs.get .rsp + BitVec.ofNat 64 src)
      (s.regs.get .rbp + BitVec.ofNat 64 dst) := by
  rw [result.memory]
  unfold writeCoordinate
  congr 1
  funext i
  simp only [serializedWords, bigEndianWord, BitVec.ofNat_add, BitVec.add_assoc, byteView_read64]

set_option maxRecDepth 16000 in
theorem publish_effect (s : Cpu) (live : s.ms = none) : Published s (execute publish s) := by
  let x := execute (publishCoordinate 96 0 5) s
  let y := execute (publishCoordinate 128 32 8) x
  have low := publish_coordinate_effect s 96 0 5 live
  have high := publish_coordinate_effect x 128 32 8 low.live
  have code : execute publish s = step succeed y := by
    unfold publish
    simp only [execute_append, x, y]
    rfl
  rw [code, succeeded _ high.live]
  refine ⟨?_, ?_, ?_, high.live, ?_, ?_⟩
  · change y.rip + 5#64 = _
    rw [show y.rip = _ from high.pc, show x.rip = _ from low.pc,
      BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · exact (Regs.get_set_ne _ _ _ _ (by decide)).trans (high.stack.trans low.stack)
  · exact (Regs.get_set_ne _ _ _ _ (by decide)).trans (high.target.trans low.target)
  · change (y.regs.set .rax 0#64).get .rax = _
    exact Regs.get_set_same _ _ _
  · change byteView y.mem = _
    rw [serialize_memory high, serialize_memory low, show x.regs.get .rsp = _ from low.stack,
      show x.regs.get .rbp = _ from low.target, BitVec.add_zero]

theorem Entry.published_result {s t : Cpu} {a : Authority} {point : ProjectivePoint}
    (h : Entry s a) (ret : AffineReturned s t point) :
    let m := byteView (execute publish t).mem
    coordinateAt m (output s).base ++ coordinateAt m ((output s).base + 32#64) =
      coordinateBytes point.x ++ coordinateBytes point.y ∧
    ∀ p, ¬ (output s).Contains p → (execute publish t).mem.read p = t.mem.read p := by
  have effect := publish_effect t ret.live
  have address : t.regs.get .rsp + 128#64 = (stack s).base + BitVec.ofNat 64 568 := by
    change _ = s.regs.get .rsp - 656#64 + _
    rw [ret.sp]
    bv_omega
  have sep := published_pair (byteView t.mem) (stack s) (output s) 568
    (t.regs.get .rsp + 96#64) rfl h.stackRead.extent h.outputWrite.extent h.stackOutput
    (by change 568 + 32 ≤ 656; decide)
  obtain ⟨low, high⟩ := Prod.mk.inj ret.values
  have field_read_view (m : Mem) (p : Val) : Crypto.P256.ModMul.X86_64.readLimbs m p =
      Crypto.P256.ModAdd.ARM64.readLimbs (byteView m) p := by
    simp only [Crypto.P256.ModMul.X86_64.readLimbs, Crypto.P256.ModAdd.ARM64.readLimbs, byteView_read64]
  rw [field_read_view] at low high
  change (Crypto.P256.ModAdd.ARM64.readLimbs (byteView t.mem) (t.regs.get .rsp + 96#64)).value = point.x at low
  rw [address] at high
  dsimp only at sep
  rw [low, high] at sep
  have memory : byteView (execute publish t).mem =
      writeCoordinate (writeCoordinate (byteView t.mem) (t.regs.get .rsp + 96#64) (output s).base)
        ((stack s).base + BitVec.ofNat 64 568) ((output s).base + 32#64) := by
    rw [effect.memory, ret.target, address]
    rfl
  refine ⟨?_, ?_⟩
  · rw [memory]
    exact sep.1
  · intro p away
    have same : (byteView (execute publish t).mem).cells p = (byteView t.mem).cells p := by
      rw [memory]
      exact sep.2 p away
    simpa only [byteView_read] using Crypto.ARM64.Imported.read8_of_cell p same

structure Accepted (s out : Cpu) (point : ProjectivePoint) : Prop where
  pc : out.rip = returnPC s
  sp : out.regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  result : coordinateAt (byteView out.mem) (output s).base ++ coordinateAt (byteView out.mem) ((output s).base + 32#64) =
    coordinateBytes point.x ++ coordinateBytes point.y
  frame : ∀ p, ¬ (stack s).Contains p → ¬ (output s).Contains p → out.mem.read p = s.mem.read p

def maxSteps : Nat := Secp256k1LiftX.X86_64.maxSteps + Secp256k1PointAffine.X86_64.Bounds.maxSteps + 58

def AcceptedTrace (s : Cpu) (a : Authority) (point : ProjectivePoint) (events : List Event) : Prop :=
  ∃ t seen, AffineReturned s t point ∧ AffineTrace s a seen ∧
    events = (seen ++ parentTrace publish t) ++ parentTrace leave (execute publish t)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem Entry.accept {s : Cpu} {a : Authority} {point : ProjectivePoint} (h : Entry s a)
    (rights : ScopedAuthority (scope s) a) (valid : liftX (inputTag s) (inputX s) = some point) :
    ∃ out events, LinkedReplay (family s.rip) a s events out ∧ Accepted s out point ∧
      events.length ≤ maxSteps ∧ AcceptedTrace s a point events := by
  obtain ⟨t, events, started, ret, count, observation⟩ := h.affine_return rights valid
  let body := execute publish t
  let code := h.executable .decompress
  have published := publish_effect t ret.live
  have bytes := h.published_result ret
  have pre := publish_replay ret.pc (started.keeps_code code (h.code .decompress))
    ⟨code.code, code.separate⟩ (h.publication_data ret) published.live
  have path := started.append pre
  have stackNow := published.sp.trans ret.sp
  have startExit : body.rip = s.rip + 0xc1#64 := by
    rw [show body.rip = _ from published.pc, ret.pc, BitVec.add_assoc]
    rfl
  have linkNow : body.mem.readSize .q (s.regs.get .rsp) = returnPC s := by
    have agreement := read_word_of_agreement s.mem body.mem (link s) h.linkRead.extent
      (fun p hit => (bytes.2 p (fun dest => h.outputLink p ⟨dest, hit⟩)).trans
        (ret.frame p (fun scratch => h.stack_link p ⟨scratch, hit⟩))) 0 (by change 8 ≤ 8; decide)
    simpa only [link, returnPC, BitVec.add_zero] using agreement
  have savedNow (i : Fin 6) : body.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i) := by
    have saved := Secp256k1PointAffine.X86_64.Readable.slice h.stackRead 608 48 (by decide : 608 + 48 ≤ 656)
    have fits : savedOffset i + 8 ≤ 48 := by unfold savedOffset; have := i.isLt; omega
    have agreement := read_word_of_agreement t.mem body.mem (saveRegion s) saved.extent
      (fun p hit => bytes.2 p (fun dest => h.stackOutput p ⟨Crypto.HMACSHA256.regionSlice_inside
        _ 608 48 h.stackRead.extent (by change _ ≤ 656; decide) p hit, dest⟩)) (savedOffset i) fits
    rw [save_base] at agreement
    exact agreement.trans (ret.saved i)
  have result := leave_effect s body published.live h.canonicalLink stackNow linkNow savedNow
  have tail := leave_replay startExit (path.keeps_code code (h.code .decompress))
    ⟨code.code, code.separate⟩ (h.leave_data stackNow published.live) result.live
  refine ⟨execute leave body, (events ++ parentTrace publish t) ++ parentTrace leave body, path.append tail,
    ⟨result.pc, result.stack, result.registers, result.live, result.status.trans published.status, ?_, ?_⟩, ?_, ⟨t, events, ret, observation, rfl⟩⟩
  · rw [result.memory]
    exact bytes.1
  · intro p stack output
    rw [result.memory]
    exact (bytes.2 p output).trans (ret.frame p stack)
  · simp only [List.length_append, parent_trace_length]
    change events.length + 33 + 8 ≤ maxSteps
    unfold maxSteps
    omega

end Discv5.Imported.Secp256k1Decompress.X86_64
