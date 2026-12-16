import ImportedProofs.Discv5PacketEncode.RISCV64HeaderField
import ImportedProofs.Discv5PacketEncode.RISCV64ClearWidth
import ImportedProofs.Discv5PacketEncode.RISCV64CopySite
import Proofs.Discv5PacketEncodeRISCV64Sealed

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

variable {j next : HeaderPoint} {xs ys : List UInt8}

open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite patchRAM)

/-- The only local register writes in the octet store blocks are to
    temporaries, the output pointer and the PC. -/
inductive Editing (p : Placement) (owned : Address → Prop) (s : Machine) : Machine → Prop where
  | beginEdit : Editing p owned s s
  | data {u : Machine} (prior : Editing p owned s u) (pc : Address) (r : Register)
      (v : RegisterType r) (ok : r = .x5 ∨ r = .x6 ∨ r = .x10) :
      Editing p owned s (advanceData u pc r v)
  | store {u : Machine} (prior : Editing p owned s u) (pc addr : Address) (v : BitVec 8)
      (safe : owned addr) : Editing p owned s (putByte u pc (p.physical addr) v)

variable {t : Machine} {owned : Address → Prop}

theorem Editing.keeps (edit : Editing p owned s t) (r : Register)
    (fixed : r ≠ .PC ∧ r ≠ .nextPC ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10) :
    t.regs.get? r = s.regs.get? r := by
  induction edit with
  | beginEdit => rfl
  | data _ _ reg v ok ih =>
    rcases ok with rfl | rfl | rfl <;>
      simp [advanceData,read_put_other,fixed.1,fixed.2.1,fixed.2.2.1,
        fixed.2.2.2.1,fixed.2.2.2.2,ih]
  | store _ _ _ _ _ ih =>
    unfold putByte
    rw [read_put_other _ _ _ _ fixed.1]
    change (put _ .nextPC _).regs.get? r = _
    rw [read_put_other _ _ _ _ fixed.2.1,ih]

theorem Editing.preserves (edit : Editing p owned s t) :
    t.regs.get? .x2 = s.regs.get? .x2 ∧ Preserved s t :=
  ⟨edit.keeps .x2 (by decide),
    edit.keeps .x9 (by decide),
    edit.keeps .x18 (by decide),
    edit.keeps .x19 (by decide),
    edit.keeps .x20 (by decide),
    edit.keeps .x21 (by decide),
    edit.keeps .x22 (by decide),
    edit.keeps .x23 (by decide),
    edit.keeps .x24 (by decide)⟩

theorem Editing.ambient (edit : Editing p owned s t)
    (ordinary : ∀ q, owned q → p.ordinary (p.physical q)) : Ambient p s t := by
  induction edit with
  | beginEdit => exact .refl _ _
  | data _ pc r v ok ih =>
    rcases ok with rfl | rfl | rfl <;> exact ih.data _ _ _ (by decide)
  | @store u _ pc addr v safe ih =>
    let q := put u .nextPC pc
    have write : Ambient p q (patchRAM q (p.physical addr) v) := by
      refine ⟨fun _ _ => rfl,rfl,rfl,fun h => h,?_,rfl,rfl,rfl,rfl⟩
      intro b outside
      apply StoreBE.RISCV64.patchRAM_outside
      intro equal
      exact outside (BitVec.eq_of_toNat_eq equal ▸ ordinary addr safe)
    exact ((ih.put_reg .nextPC pc (by decide)).trans write).put_reg .PC pc (by decide)

structure InlineSite (linked : LinkedImage) (p : Placement) (base stop : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (text : Address → Prop) (s : Machine) : Prop where
  ordinary : ∀ q, (packetScope l f text).exclusive q → p.ordinary (p.physical q)
  unique : UniqueBacking p l f text
  ready : ∀ t, Editing p (packetScope l f text).exclusive s t → Ready linked p t base stop
  write : ∀ t, Editing p (packetScope l f text).exclusive s t → ∀ pc addr,
    (packetScope l f text).exclusive addr →
    OrdinaryByteWrite (put t .nextPC pc) addr (p.physical addr)

theorem octet_at (w : Workspace l f i text) {off n : Nat} (hi : off + n < 1064) :
    (packetScope l f text).exclusive (l.head + BitVec.ofNat 64 off + BitVec.ofNat 64 n) := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact w.clear_owned hi

end Discv5.PacketEncode.RISCV64
