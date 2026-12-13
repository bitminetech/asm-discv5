import ImportedProofs.Secp256k1PointAffine.ARM64.Replay

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModMul.ARM64 (Operands serial_effect)

def ProductSite.arguments (site : ProductSite) (s : Arm64.State) : Word × Word × Word :=
  match site with
  | .xProduct => (s.readReg64 .x19, s.readReg64 .x20, s.sp)
  | .xDecode => (s.readReg64 .x19, s.readReg64 .x19, s.sp + 32#64)
  | .yProduct => (s.readReg64 .x19 + 32#64, s.readReg64 .x20 + 32#64, s.sp)
  | .yDecode => (s.readReg64 .x19 + 32#64, s.readReg64 .x19 + 32#64, s.sp + 32#64)

def ProductSite.prepared (site : ProductSite) (s : Arm64.State) := runDecoded site.prepare s
def ProductSite.callee (site : ProductSite) (s : Arm64.State) := execute site.call (site.prepared s)
def ProductSite.result (site : ProductSite) (s : Arm64.State) :=
  runDecoded Crypto.P256.ModMul.ARM64.code (site.callee s)

structure Prepared (site : ProductSite) (s t : Arm64.State) : Prop where
  destination : t.readReg64 .x0 = (site.arguments s).1
  left : t.readReg64 .x1 = (site.arguments s).2.1
  right : t.readReg64 .x2 = (site.arguments s).2.2
  table : t.readReg64 .x3 = s.readReg64 .x28
  pc : t.pc = s.pc + 16#64
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status

set_option maxHeartbeats 2000000 in
theorem ProductSite.prepare_effect (site : ProductSite) (s : Arm64.State) :
    Prepared site s (site.prepared s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [ProductSite.prepared, ProductSite.prepare, ProductSite.arguments,
      Crypto.P256.ModPow.ARM64.address, Crypto.X25519.Mul.ARM64.mov,
      runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal,
      Arm64.shift64, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x28,
      Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

theorem ProductSite.target (site : ProductSite) {s : Arm64.State} {base : Word}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    (site.callee s).pc = Crypto.P256.ModPow.ARM64.multiplyBase (powBase base) := by
  unfold ProductSite.callee ProductSite.call
  rw [call_state, multiply_base]
  change (site.prepared s).pc + _ = _
  rw [(site.prepare_effect s).pc, pc, BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  cases site <;> decide +kernel

theorem ProductSite.link (site : ProductSite) (s : Arm64.State) :
    (site.callee s).readReg64 .lr = s.pc + 20#64 := by
  unfold ProductSite.callee ProductSite.call
  rw [call_state, reg_set_pc, show ((site.prepared s).writeReg64 .lr _).readReg64 .lr =
    (site.prepared s).pc + 4#64 from rfl, (site.prepare_effect s).pc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem ProductSite.replay (site : ProductSite) {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (loaded : (affineImage base).CodeLoaded s.mem)
    (product : (images base .multiply).CodeLoaded s.mem)
    (live : s.status = .Running) (operands : Operands (site.callee s)) :
    LinkedExecution (images base) s
      (decodedEvents site.prepare s ++ [instructionObservation site.call (site.prepared s)] ++
        decodedEvents Crypto.P256.ModMul.ARM64.code (site.callee s)) (site.result s) := by
  have prepared := site.prepare_effect s
  have prep := site.prepare_replay pc loaded (prepared.status.trans live)
  have atCall : (site.prepared s).pc = base + BitVec.ofNat 64 (site.offset + 16) := by
    rw [prepared.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have branch := site.call_replay atCall (prep.keeps_code loaded) (prepared.status.trans live)
  have atProduct : (site.callee s).pc =
      Crypto.P256.ModPow.ARM64.multiplyBase (powBase base) + BitVec.ofNat 64 0 := by
    simpa using site.target pc
  have productLoaded : (images base .multiply).CodeLoaded (site.callee s).mem := by
    change (images base .multiply).CodeLoaded (site.prepared s).mem
    rw [prepared.memory]
    exact product
  have effects := serial_effect (site.callee s) operands
  obtain ⟨_, _, _, _, status⟩ := effects
  have running : (site.result s).status = .Running := status.trans (prepared.status.trans live)
  obtain ⟨events, fragment⟩ := fragment_replay Crypto.P256.ModMul.ARM64.verified_code.2
    atProduct productLoaded running
  have child := replay_linked (imageAt := images base) (routine := .multiply) fragment
    (checkStraightLine_permitted Crypto.P256.ModMul.ARM64.verified_code.2)
  rw [fragment.decoded_events] at child
  exact (prep.append branch).append child

end Discv5.Imported.Secp256k1PointAffine.ARM64
