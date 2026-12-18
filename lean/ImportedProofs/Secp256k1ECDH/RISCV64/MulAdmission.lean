import ImportedProofs.Secp256k1ECDH.RISCV64.MulPool

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Secp256k1LiftX (ProjectivePoint)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Secp256k1PointMul.RISCV64 (fetchRegion)
open Secp256k1PublicKey.RISCV64 (RawMultiply)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
attribute [local irreducible] liftState

theorem Entry.slotValid {s : CPU} (h : Entry s) {r : Region} {off n : Nat}
    (slice : r = regionSlice (stack s) off n) (fits : off + n ≤ 1392) : r.Valid := by
  rw [slice]
  exact regionSlice_valid _ _ _ h.stackRead.extent fits

theorem Entry.slotAligned {s : CPU} (h : Entry s) {r : Region} {off n : Nat}
    (slice : r = regionSlice (stack s) off n) (even : off % 8 = 0) : r.base.toNat % 8 = 0 := by
  rw [slice]
  exact stack_aligned h off n even

theorem mul_permissions {s u t : CPU} {events setup}
    (trace : ValidationTrace s u events)
    (path : Replay (part (s.pc + 0x1ba#64) setupBytes) u setup t) :
    ∀ p, t.mem.perm p = s.mem.perm p := by
  obtain ⟨v, _, before, _, same⟩ := trace.peerFrame
  intro p
  rw [path.keeps_permissions, same, before.keeps_permissions]

theorem MulPool.loaded {s t : CPU} (pool : MulPool s) (h : Entry s)
    (frame : StackFrame s t) (perm : ∀ p, t.mem.perm p = s.mem.perm p) :
    Loaded (mulImages s.pc) t.mem := by
  have original := loaded_mul h.loaded
  constructor
  · intro i j hj
    have offset := caller_region_contains_offset _ (pool.codeValid i) j
      (show j < Crypto.Keccak256.byteLength ((mulImages s.pc).bytes i) + 2 from by omega)
    have away := fun hit => h.stackImage _ ⟨hit, pool.codeInside i _ offset⟩
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (frame _ away))).trans (original.bytes i j hj)
  · intro i j hj
    dsimp only
    rw [perm]
    exact original.readOnly i j hj

theorem Entry.mulAdmission {s u t : CPU} {events setup} {p : ProjectivePoint}
    (h : Entry s) (pool : MulPool s)
    (trace : ValidationTrace s u events) (state : Validated s u)
    (call : MulCall s.pc u t) (lift : peerPoint s = some p)
    (path : Replay (part (s.pc + 0x1ba#64) setupBytes) u setup t)
    (fetch : ∀ i, s.mem.canExec (fetchRegion (mulBase s.pc) i).base
      (fetchRegion (mulBase s.pc) i).bytes = true) :
    RawMultiply (mulBase s.pc) t := by
  have slots := mul_stack h state call
  have data := mul_values h state call lift
  have frame := mul_frame h trace state call
  have constants := pool.keep h frame
  have scratch := h.substack slots.scratch (by decide)
  have out := h.substack slots.output (by decide)
  have key := h.substack slots.key (by decide)
  have src := h.substack slots.input (by decide)
  have perm := mul_permissions trace path
  have read (p : Addr) (ok : s.mem.canRead p 1 = true) : t.mem.canRead p 1 = true := by
    obtain ⟨v, _, before, _, same⟩ := trace.peerFrame
    have grant : (Crypto.RISCV64.Access.read p .byte).permitted s.mem = true := by
      simpa [Crypto.RISCV64.Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using ok
    have current : (Crypto.RISCV64.Access.read p .byte).permitted u.mem = true := by
      rw [same]
      exact before.keeps_access _ grant
    simpa [Crypto.RISCV64.Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using
      path.keeps_access _ current
  have write (p : Addr) (ok : s.mem.canWrite p 1 = true) : t.mem.canWrite p 1 = true := by
    rw [Arm64.Memory.canWrite, allPerm_eq_of_perm perm]
    exact ok
  exact {
    pc := call.pc
    codeValid := pool.codeValid
    loaded := pool.loaded h frame perm
    codeAligned := fun i => (h.executable (.mul i)).align
    codeExec := by
      intro i
      rw [Arm64.Memory.canExec, allPerm_eq_of_perm perm]
      exact fetch i
    stackSize := slots.available
    stackAligned := slots.aligned
    returnAligned := by
      rw [slots.continuation, BitVec.toNat_add]
      have aligned : s.pc.toNat % 8 = 0 := h.imageRead.aligned
      change (s.pc.toNat + 0x1cc) % 2 ^ 64 % 2 = 0
      omega
    returnOutside := by rw [slots.continuation]; exact pool.outside
    stackInput := h.separate slots.scratch slots.input (by decide) (by decide)
    stackScalar := h.separate slots.scratch slots.key (by decide) (by decide)
    stackOutput := h.separate slots.scratch slots.output (by decide) (by decide)
    stackCode := fun i => h.stackAway scratch (pool.codeInside i)
    outputCode := fun i => h.stackAway out (pool.codeInside i)
    stackModulus := h.stackAway scratch pool.modulusInside
    outputModulus := h.stackAway out pool.modulusInside
    stackB3 := h.stackAway scratch pool.b3Inside
    outputB3 := h.stackAway out pool.b3Inside
    outputInput := fun p hit => h.separate slots.input slots.output (by decide) (by decide) p hit.symm
    outputScalar := fun p hit => h.separate slots.key slots.output (by decide) (by decide) p hit.symm
    inputRead := ⟨h.slotValid slots.input (by decide), h.slotAligned slots.input (by decide),
      fun p hit => read p (h.stackRead.bytes p (src p hit))⟩
    scalarRead := ⟨h.slotValid slots.key (by decide), h.slotAligned slots.key (by decide),
      fun p hit => read p (h.stackRead.bytes p (key p hit))⟩
    stackRead := ⟨h.slotValid slots.scratch (by decide), h.slotAligned slots.scratch (by decide),
      fun p hit => read p (h.stackRead.bytes p (scratch p hit))⟩
    stackWrite := ⟨h.slotValid slots.scratch (by decide), h.slotAligned slots.scratch (by decide),
      fun p hit => write p (h.stackWrite.bytes p (scratch p hit))⟩
    outputWrite := ⟨h.slotValid slots.output (by decide), h.slotAligned slots.output (by decide),
      fun p hit => write p (h.stackWrite.bytes p (out p hit))⟩
    modulusRead := ⟨pool.modulusValid, pool.modulusAligned,
      fun p hit => read p (h.imageRead.bytes p (pool.modulusInside p hit))⟩
    b3Read := ⟨pool.b3Valid, pool.b3Aligned,
      fun p hit => read p (h.imageRead.bytes p (pool.b3Inside p hit))⟩
    modulusValue := constants.modulusValue
    inverseValue := constants.inverseValue
    oneValue := constants.oneValue
    b3Value := constants.b3Value
    reduced := data.reduced
    point := data.valid
  }

end Discv5.Imported.Secp256k1ECDH.RISCV64
