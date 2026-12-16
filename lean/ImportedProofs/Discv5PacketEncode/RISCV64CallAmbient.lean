import ImportedProofs.Discv5PacketEncode.RISCV64Ambient
import ImportedProofs.Discv5PacketEncode.RISCV64ClearExtras
import ImportedProofs.Discv5PacketEncode.RISCV64SeqRun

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

open Crypto.RISCV64.SailPort (IsSystemRegister)
open Discv5.Reseed.RISCV64 (put_populated)

variable {t : Machine}

theorem Ambient.put_reg (first : Ambient p s t) (r : Register) (v : RegisterType r)
    (ok : ¬IsSystemRegister r ∧ r ≠ .x3 ∧ r ≠ .x4) :
    Ambient p s (put t r v) := by
  apply first.trans
  exact ⟨fun q sys => read_put_other _ _ _ _ (by intro eq; exact ok.1 (eq ▸ sys)),
    read_put_other _ _ _ _ (Ne.symm ok.2.1),read_put_other _ _ _ _ (Ne.symm ok.2.2),
    put_populated _ _ _,.same rfl,rfl,rfl,rfl,rfl⟩

theorem Ambient.data (first : Ambient p s t) (pc : Address) (r : Register) (v : RegisterType r)
    (ok : ¬IsSystemRegister r ∧ r ≠ .x3 ∧ r ≠ .x4) :
    Ambient p s (advanceData t pc r v) :=
  ((first.put_reg .nextPC pc (by decide)).put_reg r v ok).put_reg .PC pc (by decide)

theorem Filling.ambient (p : Placement) (h : Filling s t) : Ambient p s t := by
  induction h with
  | start => exact .refl _ _
  | dst _ _ _ ih => exact ih.data _ .x10 _ (by decide)
  | src _ _ _ ih => exact ih.data _ .x11 _ (by decide)
  | count _ _ _ ih => exact ih.data _ .x12 _ (by decide)

theorem Ambient.dispatch (first : Ambient p s t) (dest ret : Address) :
    Ambient p s (dispatchTo t dest ret) :=
  ((first.put_reg .nextPC dest (by decide)).put_reg .x1 ret (by decide)).put_reg .PC dest (by decide)

theorem Ambient.branch (first : Ambient p s t) (dest : Address) :
    Ambient p s (branchState t dest) :=
  (first.put_reg .nextPC dest (by decide)).put_reg .PC dest (by decide)

theorem field_entry_ambient (s : Machine) (k : Field) (l : Layout) :
    Ambient p s (copyStart linked base (fieldTransfer k) (setupField l base s k)) := by
  have step : Filling s (setupField l base s k) := by
    cases k
    · exact .count (.src (.dst .start _ _) _ _) _ _
    · exact .count (.src (.dst .start _ _) _ _) _ _
    · exact .count (.src .start _ _) _ _
    · exact .count (.src (.dst .start _ _) _ _) _ _
    · exact .count (.src .start _ _) _ _
    · exact .count (.src .start _ _) _ _
    · exact .count (.src (.dst .start _ _) _ _) _ _
  exact (step.ambient p).dispatch _ _

theorem protocol_entry_ambient (s : Machine) :
    Ambient p s (copyStart linked base Transfer.copyProtocol (protocolArgs s base)) := by
  have step : Filling s (protocolArgs s base) :=
    .count (.src (.src .start _ _) _ _) _ _
  exact (step.ambient p).dispatch _ _

theorem record_entry_ambient (s : Machine) (l : Layout) :
    Ambient p s (copyStart linked base Transfer.copyRecord (recordArgs s base l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount)) := by
  have step : Filling s (recordArgs s base l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount) :=
    .count (.src (.src (.src .start _ _) _ _) _ _) _ _
  exact (step.ambient p).dispatch _ _

theorem sequence_entry_ambient (s : Machine) (v : Address) :
    Ambient p s (sequenceStart linked base (sequenceArgs s base v)) := by
  have step : Filling s (sequenceArgs s base v) := .count (.src .start _ _) _ _
  exact (step.ambient p).dispatch _ _

end Discv5.PacketEncode.RISCV64
