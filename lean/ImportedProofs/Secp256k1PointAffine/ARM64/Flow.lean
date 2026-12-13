import ImportedProofs.Secp256k1PointAffine.ARM64.Entry
import ImportedProofs.Secp256k1PointAffine.ARM64.Product
import ImportedProofs.Secp256k1PointAffine.ARM64.PowerReplay

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModMul.ARM64 (Operands)
open Crypto.Baseline (BorrowScope)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow)

def powerEntry (s : Arm64.State) := execute exponentiateCall (entryState s)

theorem power_target (s : Arm64.State) (grants : EntryGrants s) :
    (powerEntry s).pc = powBase s.pc := by
  unfold powerEntry exponentiateCall
  rw [call_state]
  change (entryState s).pc + _ = _
  rw [(entry_effect s grants).pc, BitVec.add_assoc]
  rfl

theorem power_link (s : Arm64.State) (grants : EntryGrants s) :
    (powerEntry s).readReg64 .lr = s.pc + 80#64 := by
  unfold powerEntry exponentiateCall
  rw [call_state, reg_set_pc, show ((entryState s).writeReg64 .lr _).readReg64 .lr =
    (entryState s).pc + 4#64 from rfl, (entry_effect s grants).pc, BitVec.add_assoc]
  rfl

attribute [local irreducible] Crypto.P256.ModPow.ARM64.Invocation.returned
attribute [local irreducible] Crypto.P256.ModPow.ARM64.Invocation.trace

structure Prefix (s : Arm64.State) (parent : BorrowScope) where
  grants : EntryGrants s
  live : s.status = .Running
  loaded : (affineImage s.pc).CodeLoaded s.mem
  multiplier : (images s.pc .multiply).CodeLoaded s.mem
  power : PowerInvocation s.pc
  admitted : power.cpu = powerView s.pc (powerEntry s)
  loans : ChildBorrow parent (Crypto.P256.ModPow.ARM64.scopeAt (powBase s.pc) (powerEntry s))
  stable : ∀ p, (Crypto.P256.ModPow.ARM64.scopeAt (powBase s.pc) (powerEntry s)).protected p →
    (powerEntry s).mem.isLazyFree p = false

def productEvents (site : ProductSite) (s : Arm64.State) : List InstructionObservation :=
  decodedEvents site.prepare s ++ [instructionObservation site.call (site.prepared s)] ++
    decodedEvents Crypto.P256.ModMul.ARM64.code (site.callee s)

def prefixEvents {s : Arm64.State} {parent : BorrowScope} (path : Prefix s parent) : List InstructionObservation :=
  decodedEvents entry s ++ [instructionObservation exponentiateCall (entryState s)] ++ path.power.trace

structure PrefixReplay {s : Arm64.State} {parent : BorrowScope} (path : Prefix s parent) where
  out : Arm64.State
  run : LinkedExecution (images s.pc) s (prefixEvents path) out
  outcome : PowerReplayResult path.power (powerEntry s) out parent

theorem prefix_replay {s : Arm64.State} {parent : BorrowScope} (path : Prefix s parent) :
    Nonempty (PrefixReplay path) := by
  have opened := entry_effect s path.grants
  have entryRun := entry_replay rfl path.loaded (opened.status.trans path.live)
  have jump := exponentiate_replay opened.pc (entryRun.keeps_code path.loaded) (opened.status.trans path.live)
  obtain ⟨out, exponentiate, result⟩ :=
    power_replay_actual path.power (powerEntry s) parent path.admitted path.loans path.stable
  exact ⟨⟨out, (entryRun.append jump).append exponentiate, result⟩⟩

def xDecodeEntry (s : Arm64.State) := ProductSite.xProduct.result s
def yProductEntry (s : Arm64.State) := ProductSite.xDecode.result (xDecodeEntry s)
def yDecodeEntry (s : Arm64.State) := ProductSite.yProduct.result (yProductEntry s)
def exitEntry (s : Arm64.State) := ProductSite.yDecode.result (yDecodeEntry s)

private theorem ProductSite.result_status (site : ProductSite) (s : Arm64.State)
    (operands : Operands (site.callee s)) : (site.result s).status = s.status := by
  obtain ⟨_, _, _, _, status⟩ := Crypto.P256.ModMul.ARM64.serial_effect _ operands
  exact status.trans (site.prepare_effect s).status

private theorem ProductSite.result_pc (site : ProductSite) (s : Arm64.State)
    (operands : Operands (site.callee s)) : (site.result s).pc = s.pc + 20#64 := by
  obtain ⟨_, _, _, pc, _⟩ := Crypto.P256.ModMul.ARM64.serial_effect _ operands
  exact pc.trans (site.link s)

attribute [local irreducible] ProductSite.result

structure SuffixGrants (afterPower : Arm64.State) : Prop where
  xProduct : Operands (ProductSite.xProduct.callee afterPower)
  xDecode : Operands (ProductSite.xDecode.callee (xDecodeEntry afterPower))
  yProduct : Operands (ProductSite.yProduct.callee (yProductEntry afterPower))
  yDecode : Operands (ProductSite.yDecode.callee (yDecodeEntry afterPower))
  returns : (runDecoded exit (exitEntry afterPower)).status = .Running

def trace {s : Arm64.State} {parent : BorrowScope} (path : Prefix s parent)
    (afterPower : Arm64.State) : List InstructionObservation :=
  prefixEvents path ++ productEvents .xProduct afterPower ++ productEvents .xDecode (xDecodeEntry afterPower) ++
    productEvents .yProduct (yProductEntry afterPower) ++ productEvents .yDecode (yDecodeEntry afterPower) ++
    decodedEvents exit (exitEntry afterPower)

set_option maxHeartbeats 4000000 in
theorem whole_replay {s : Arm64.State} {parent : BorrowScope} {path : Prefix s parent}
    (first : PrefixReplay path) (grants : SuffixGrants first.out) :
    LinkedExecution (images s.pc) s (trace path first.out) (runDecoded exit (exitEntry first.out)) := by
  let afterPower := first.out
  have opened := first.run
  have productLoaded : (images s.pc .multiply).CodeLoaded afterPower.mem :=
    opened.keeps_code path.multiplier
  have pc0 : afterPower.pc = s.pc + 80#64 := by
    have same : afterPower.pc = path.power.returned.pc :=
      (congrArg Arm64.State.pc first.outcome.cpu).symm
    have args : path.power.cpu.readReg64 .lr = (powerView s.pc (powerEntry s)).readReg64 .lr :=
      congrArg (fun t : Arm64.State => t.readReg64 .lr) path.admitted
    exact same.trans (path.power.returned_pc.trans (args.trans (power_link s path.grants)))
  have live0 : afterPower.status = .Running := first.outcome.live
  have stage0 := ProductSite.xProduct.replay (base := s.pc) (s := afterPower) pc0 (opened.keeps_code path.loaded) productLoaded live0 grants.xProduct
  have pc1 : (xDecodeEntry afterPower).pc = s.pc + 100#64 := by
    rw [xDecodeEntry, ProductSite.result_pc _ _ grants.xProduct, pc0, BitVec.add_assoc]
    rfl
  have live1 : (xDecodeEntry afterPower).status = .Running :=
    (ProductSite.result_status _ _ grants.xProduct).trans live0
  have stage1 := ProductSite.xDecode.replay (base := s.pc) (s := xDecodeEntry afterPower) pc1 (stage0.keeps_code (opened.keeps_code path.loaded))
    (stage0.keeps_code productLoaded) live1 grants.xDecode
  have pc2 : (yProductEntry afterPower).pc = s.pc + 120#64 := by
    rw [yProductEntry, ProductSite.result_pc _ _ grants.xDecode, pc1, BitVec.add_assoc]
    rfl
  have live2 : (yProductEntry afterPower).status = .Running :=
    (ProductSite.result_status _ _ grants.xDecode).trans live1
  have throughX := (opened.append stage0).append stage1
  have stage2 := ProductSite.yProduct.replay (base := s.pc) (s := yProductEntry afterPower) pc2 (throughX.keeps_code path.loaded)
    ((stage0.append stage1).keeps_code productLoaded) live2 grants.yProduct
  have pc3 : (yDecodeEntry afterPower).pc = s.pc + 140#64 := by
    rw [yDecodeEntry, ProductSite.result_pc _ _ grants.yProduct, pc2, BitVec.add_assoc]
    rfl
  have live3 : (yDecodeEntry afterPower).status = .Running :=
    (ProductSite.result_status _ _ grants.yProduct).trans live2
  have throughYProduct := throughX.append stage2
  have stage3 := ProductSite.yDecode.replay (base := s.pc) (s := yDecodeEntry afterPower) pc3 (throughYProduct.keeps_code path.loaded)
    (((stage0.append stage1).append stage2).keeps_code productLoaded) live3 grants.yDecode
  have throughY := throughYProduct.append stage3
  have pc4 : (exitEntry afterPower).pc = s.pc + 160#64 := by
    rw [exitEntry, ProductSite.result_pc _ _ grants.yDecode, pc3, BitVec.add_assoc]
    rfl
  exact throughY.append (exit_replay (base := s.pc) (s := exitEntry afterPower) pc4 (throughY.keeps_code path.loaded) grants.returns)

end Discv5.Imported.Secp256k1PointAffine.ARM64
