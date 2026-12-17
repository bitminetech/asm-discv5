import ImportedProofs.Discv5NodesSend.RISCV64Effect
import ImportedProofs.Discv5NodesSend.Piece
import Proofs.Discv5StoreBERISCV64Contract

noncomputable section

namespace Discv5.NodesSend.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

variable {a b : Id}

def scalarLayout (p : Placement) : StoreBE.RISCV64.Placement :=
  ⟨p.physical,p.executable,p.writable,p.ordinary⟩

theorem physical_index (g : Space l i r code) (h : Slice l code a b)
    (distinct : Reply.RISCV64.Unique p l (loan l code)) (j k : Nat) (hj : j < b.length) (hk : k < b.length)
    (neq : j ≠ k) :
    p.physical (atField l a.length + BitVec.ofNat 64 j) ≠
      p.physical (atField l a.length + BitVec.ofNat 64 k) := by
  intro eq
  have va := distinct _ _ (h.area g (h.byte j hj)) (h.area g (h.byte k hk)) eq
  have idx := congrArg BitVec.toNat ((BitVec.add_right_inj (atField l a.length)).mp va)
  have cap := h.length
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
    Nat.mod_eq_of_lt (by omega : k < 2^64)] at idx
  exact neq idx

theorem read_bytes_write (g : Space l i r code) (h : Slice l code a b)
    (distinct : Reply.RISCV64.Unique p l (loan l code))
    (written : t.mem = (Copy.RISCV64.outputMemory (ReqidOut.RISCV64.layout p) s (atField l a.length) b).mem) :
    ∀ j (hj : j < b.length),
      (ramView p t).read8 (atField l a.length + BitVec.ofNat 64 j) = b[j] := by
  intro j hj
  change (t.mem[(p.physical (atField l a.length + BitVec.ofNat 64 j)).toNat]?).getD 0 = _
  have out := Copy.RISCV64.outputMemory_get (ReqidOut.RISCV64.layout p) s (atField l a.length) b j hj
    (physical_index g h distinct)
  rw [written]
  exact congrArg (fun z : Option (BitVec 8) => z.getD 0) out

theorem read_scalar_write (g : Space l i r code) (h : Slice l code a b)
    (distinct : Reply.RISCV64.Unique p l (loan l code))
    (written : t.mem = (StoreBE.RISCV64.outputMemory (scalarLayout p) s (atField l a.length) b).mem) :
    ∀ j (hj : j < b.length),
      (ramView p t).read8 (atField l a.length + BitVec.ofNat 64 j) = b[j] := by
  intro j hj
  change (t.mem[(p.physical (atField l a.length + BitVec.ofNat 64 j)).toNat]?).getD 0 = _
  have out := StoreBE.RISCV64.outputMemory_get (scalarLayout p) s (atField l a.length) b j hj
    (physical_index g h distinct)
  rw [written]
  exact congrArg (fun z : Option (BitVec 8) => z.getD 0) out

end Discv5.NodesSend.RISCV64
