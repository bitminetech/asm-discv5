import Proofs.Discv5IDVerifyARM64DigestRun
import Proofs.Discv5IDVerifyARM64Return

namespace Discv5.IDVerify.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice stackRegion_aligned regionSlice regionSlice_inside
  regionSlice_valid readGrant_slice writeGrant_slice regionSlices_disjoint)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.ModPow (encodeMont)
open Discv5.Imported
open AES128GHASH.RV64 (octets)

namespace Verifier
export Secp256k1Verify.ARM64 (Entry CurveConstants images Routine linked)
end Verifier

set_option maxRecDepth 12000

def callerSignature (s : State) : Region := regionSlice (callerHeader s) 96 64

structure VerifyTable (m : Memory) (base : BitVec 64) : Prop where
  modulus : (readLimbs m (base + 0x1248#64)).value = Secp256k1LiftX.prime
  inverse : m.read64 (base + 0x1268#64) = 0xd838091dd2253531#64
  one : (readLimbs m (base + 0x1270#64)).value = encodeMont Secp256k1LiftX.prime 1
  r2 : (readLimbs m (base + 0x1290#64)).value = 0x1000007a2000e90a1
  seven : (readLimbs m (base + 0x1378#64)).value = 0x700001ab7
  exponent : (readLimbs m (base + 0x13b8#64)).value = Secp256k1LiftX.sqrtExponent
  orderValue : (readLimbs m (base + BitVec.ofNat 64 Secp256k1Verify.ARM64.orderRecordOffset)).value =
    Secp256k1Verify.order
  orderInverse : m.read64 (base + BitVec.ofNat 64 (Secp256k1Verify.ARM64.orderRecordOffset + 32)) =
    BitVec.ofNat 64 Secp256k1Verify.montgomeryWord
  orderOne : (readLimbs m (base + BitVec.ofNat 64 (Secp256k1Verify.ARM64.orderRecordOffset + 40))).value =
    encodeMont Secp256k1Verify.order 1
  orderR2 : (readLimbs m (base + BitVec.ofNat 64 (Secp256k1Verify.ARM64.orderRecordOffset + 72))).value =
    Secp256k1Verify.montgomeryR2
  inverseExponent : (readLimbs m (base + BitVec.ofNat 64 Secp256k1Verify.ARM64.inverseExponentOffset)).value =
    Secp256k1Verify.order - 2
  lowS : (readLimbs m (base + BitVec.ofNat 64 Secp256k1Verify.ARM64.halfOrderOffset)).value = Secp256k1Verify.halfOrder
  gx : (readLimbs m (base + 0x1318#64)).value =
    0x9981e643e9089f48979f48c033fd129c231e295329bc66dbd7362e5a487e2097
  gy : (readLimbs m (base + 0x1338#64)).value =
    0xcf3f851fd4a582d670b6b59aac19c1368dfc5d5d1f1dc64db15ea6d2d3dbabe2
  b3 : (readLimbs m (base + 0x1358#64)).value = 0x1500005025
  exp : (readLimbs m (base + 0x1398#64)).value = Secp256k1PointAffine.inverseExponent

structure VerifyLinked (layout : LinkLayout) (s : State) : Prop where
  code : ∀ r, (Verifier.images (verifyAddress s.pc layout) r).CodeLoaded s.mem
  footprint : ∀ r i, i < (Verifier.images (verifyAddress s.pc layout) r).code.length →
    (verifyImage layout s).Contains ((Verifier.images (verifyAddress s.pc layout) r).base + BitVec.ofNat 64 i)
  aligned : (verifyAddress s.pc layout).toNat % 8 = 0
  grant : Readable s.mem (verifyImage layout s)
  table : VerifyTable s.mem (verifyAddress s.pc layout)
  separate : (stack s).Disjoint (verifyImage layout s)
  outputCode : (output s).Disjoint (verifyImage layout s)
  outputKey : (output s).Disjoint (callerKey s)
  outputSignature : (output s).Disjoint (callerSignature s)
  outputWrapper : (output s).Disjoint (wrapperCode s)
  continuationOutside : ¬ (verifyImage layout s).Contains (s.pc + 0x94#64)

def verifyChild (layout : LinkLayout) (initial s : State) : State :=
  Call.child layout initial.pc .verify (verifySetup s)

structure VerifyRegisters (initial child : State) (layout : LinkLayout) : Prop where
  pc : child.pc = verifyAddress initial.pc layout
  sp : child.sp = initial.sp - 288#64
  link : child.readReg64 .lr = initial.pc + 0x94#64
  key : child.readReg64 .x0 = (callerKey initial).base
  digest : child.readReg64 .x1 = (digestBuffer initial).base
  signature : child.readReg64 .x2 = (callerSignature initial).base
  output : child.readReg64 .x3 = (output initial).base
  live : child.status = .Running

theorem prepareVerify {layout : LinkLayout} {initial s : State} (entry : CallerEntry layout initial)
    (h : Hashed initial s) :
    BoundedTrace (program initial.pc layout) s (verifyChild layout initial s) 5
      (callScope layout initial) ∧
      VerifyRegisters initial (verifyChild layout initial s) layout ∧
      (verifyChild layout initial s).mem = s.mem ∧
      FetchedTrace (program initial.pc layout) s (Crypto.HMACSHA256.ARM64.decodedEvents verifyCode s ++
        [instructionObservation (Call.verify.instruction layout) (verifySetup s)]) (verifyChild layout initial s) := by
  have atCall : (verifySetup s).pc = initial.pc + 0x90#64 := by
    change s.pc + 16#64 = _
    rw [h.pc, BitVec.add_assoc]
    rfl
  have loaded := entry.wrapperPreserved h.outside
  have ready : (runDecoded verifyCode s).status = .Running := by
    rw [verify_setup_effect]
    exact h.live
  have before := fragment_bound (body_decoded layout).2.2.2.2.1 h.pc loaded ready
    (scope := callScope layout initial) (fun _ point => .inl (.inl point))
    (fun e member item present j hj => .inl (free_decoded verifyCode s
      (by decide +kernel) e member item present j hj))
  rw [verify_setup_effect] at before
  have branchFetch : ∀ j < 4,
      (callScope layout initial).protected ((verifySetup s).pc + BitVec.ofNat 64 j) := by
    rw [atCall]
    exact entry.wrapperFetch 0x90 (by decide)
  have jump := call_bound (layout := layout) .verify atCall loaded h.live branchFetch
  have physical := fragment_trace (body_decoded layout).2.2.2.2.1 h.pc loaded ready
  rw [verify_setup_effect] at physical
  refine ⟨before.append jump, ⟨rfl, h.sp, ?_, h.key, ?_, ?_, h.output, h.live⟩, rfl,
    physical.append (call_trace .verify atCall loaded h.live)⟩
  · change (verifySetup s).pc + 4#64 = _
    rw [atCall, BitVec.add_assoc]
    rfl
  · change s.sp + 160#64 = _
    rw [h.sp]
    rfl
  · change s.readReg64 .x20 + 96#64 = _
    rw [h.header]
    rfl

theorem VerifyTable.preserve {m n : Memory} {r : Region}
    (table : VerifyTable m r.base) (valid : r.Valid) (size : r.bytes = 0x1418)
    (cells : ∀ p, r.Contains p → n.cells p = m.cells p) : VerifyTable n r.base := by
  have limbs (off : Nat) (fits : off + 32 ≤ 0x1418) :
      readLimbs n (r.base + BitVec.ofNat 64 off) = readLimbs m (r.base + BitVec.ofNat 64 off) :=
    read_limbs_on valid cells off (size ▸ fits)
  have word (off : Nat) (fits : off + 8 ≤ 0x1418) :
      n.read64 (r.base + BitVec.ofNat 64 off) = m.read64 (r.base + BitVec.ofNat 64 off) :=
    read_word_on valid cells off (size ▸ fits)
  constructor
  · rw [limbs 0x1248 (by decide +kernel)]
    exact table.modulus
  · rw [word 0x1268 (by decide +kernel)]
    exact table.inverse
  · rw [limbs 0x1270 (by decide +kernel)]
    exact table.one
  · rw [limbs 0x1290 (by decide +kernel)]
    exact table.r2
  · rw [limbs 0x1378 (by decide +kernel)]
    exact table.seven
  · rw [limbs 0x13b8 (by decide +kernel)]
    exact table.exponent
  · rw [limbs Secp256k1Verify.ARM64.orderRecordOffset (by decide +kernel)]
    exact table.orderValue
  · rw [word (Secp256k1Verify.ARM64.orderRecordOffset + 32) (by decide +kernel)]
    exact table.orderInverse
  · rw [limbs (Secp256k1Verify.ARM64.orderRecordOffset + 40) (by decide +kernel)]
    exact table.orderOne
  · rw [limbs (Secp256k1Verify.ARM64.orderRecordOffset + 72) (by decide +kernel)]
    exact table.orderR2
  · rw [limbs Secp256k1Verify.ARM64.inverseExponentOffset (by decide +kernel)]
    exact table.inverseExponent
  · rw [limbs Secp256k1Verify.ARM64.halfOrderOffset (by decide +kernel)]
    exact table.lowS
  · rw [limbs 0x1318 (by decide +kernel)]
    exact table.gx
  · rw [limbs 0x1338 (by decide +kernel)]
    exact table.gy
  · rw [limbs 0x1358 (by decide +kernel)]
    exact table.b3
  · rw [limbs 0x1398 (by decide +kernel)]
    exact table.exp

end Discv5.IDVerify.ARM64
