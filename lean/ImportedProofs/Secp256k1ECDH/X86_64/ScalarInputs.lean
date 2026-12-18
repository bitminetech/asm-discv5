import ImportedProofs.Secp256k1ECDH.X86_64.Scalar
import Proofs.P256PointLoad.WordMemory

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid regionSlice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.PointLoad (read_be_limbs_on)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement)
open Crypto.Kzg.FrFromDigest (digestWords)

set_option maxRecDepth 15000

theorem PeerReady.outside {s u : Cpu} {a : Authority} (r : PeerReady s u) (h : Entry s a)
    (p : Val) (away : ¬ (Secp256k1ECDH.X86_64.stack s).Contains p) : u.mem.read p = (liftState s).mem.read p := by
  apply r.frame
  · rw [h.lift_stack]
    exact fun hit => away (regionSlice_inside _ _ _ h.stackRead.extent (by change 480 + 432 ≤ 1264; decide) p hit)
  · rw [h.lift_output]
    exact fun hit => away (regionSlice_inside _ _ _ h.stackRead.extent (by change 920 + 96 ≤ 1264; decide) p hit)

theorem PeerReady.key {s u : Cpu} {a : Authority} (r : PeerReady s u) (h : Entry s a)
    (rights : ScopedAuthority (scope s) a) :
    digestWords (byteView u.mem) (u.regs.get .rbp) = digestWords (byteView s.mem) (s.regs.get .rsi) := by
  have same p (hit : (secret s).Contains p) :
      (byteView u.mem).cells p = (byteView s.mem).cells p := by
    simp only [byteView, Arm64.Memory.ofFn]
    congr 2
    rw [r.outside h p (fun scratch => h.stackSecret p ⟨scratch, hit⟩)]
    apply h.lift_run.keeps_unwritable
    intro grant
    cases rights.write p grant with
    | inl scratch => exact h.stackSecret p ⟨scratch, hit⟩
    | inr dest => exact h.outputSecret p ⟨dest, hit⟩
  rw [r.scalar]
  simpa only [secret, BitVec.add_zero] using read_be_limbs_on h.secretRead.extent same 0 (by decide : 0 + 32 ≤ 32)

theorem order_location {u : Cpu} {base : Val} (pc : u.rip = base + 0x2f#64) (live : u.ms = none) :
    (atCompare u).regs.get .rdx = base + BitVec.ofNat 64 orderOffset ∧
    (atCompare u).mem = u.mem ∧ (atCompare u).ms = none := by
  have read := read_scalar u live
  have table := order_address (readKey u) (read.live.trans live)
  refine ⟨?_, table.memory.trans read.mem, table.live.trans (read.live.trans live)⟩
  rw [show (atCompare u).regs.get .rdx = _ from table.table, show (readKey u).rip = _ from read.pc, pc]
  simp [orderOffset, BitVec.add_assoc]

theorem PeerReady.order {s u : Cpu} {a : Authority} (r : PeerReady s u) (h : Entry s a)
    (rights : ScopedAuthority (scope s) a) (pc : u.rip = s.rip + 0x2f#64)
    (value : (readLimbs s.mem (s.rip + BitVec.ofNat 64 orderOffset)).value = Secp256k1PublicKey.order) :
    (modulusWordsAt (atCompare u)).value = Secp256k1PublicKey.order := by
  have same p (hit : (linked s).Contains p) := (r.outside h p (fun scratch => h.stackCode p ⟨scratch, hit⟩)).trans
    (h.lift_image_octet rights p hit)
  have fit : orderOffset + 32 ≤ (linked s).bytes := by change orderOffset + 32 ≤ 0x23b8; decide
  have table := read_limbs_of_agreement s.mem u.mem (regionSlice (linked s) orderOffset 32)
    (regionSlice_valid _ _ _ h.image.extent fit) (by change 32 ≤ 32; decide)
    (fun p hit => same p (regionSlice_inside _ _ _ h.image.extent fit p hit))
  simp only [modulusWordsAt, (order_location pc r.live).1, (order_location pc r.live).2.1]
  exact (congrArg (·.value) table).trans value

end Discv5.Imported.Secp256k1ECDH.X86_64
