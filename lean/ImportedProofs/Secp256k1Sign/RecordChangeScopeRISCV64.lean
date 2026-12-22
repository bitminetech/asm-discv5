import ImportedProofs.Secp256k1Sign.RecordChangeEntryPairRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeEndpointPairRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open LeanRV64D Crypto.RISCV64
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Discv5.Reseed.RISCV64 (VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.RISCV64.SailPort
variable {parent : Address} {s : CPU}

variable {t w : CPU} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {b : Bucket.RISCV64.Placement} {m n k out : RegisterMachine}

variable {u z v : CPU} {more also : Address → Prop}
    {a child : NestedBuild l layout p (Change.next x req.writes)}

open Crypto.Baseline (BorrowScope)
variable {r : Runtime layout p.ordinary} {scope : BorrowScope}

open Discv5.Copy.RISCV64 (virtualMemory LinuxBoundary codeRegion)
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
variable {buffer : Address} {actual : Nat} {key alt : Fn} {stack : Address → Prop}

variable {snapshot : List Copy.RISCV64.Access} {tick : Nat} {ep : Bool}
    {caller call : RegisterMachine} {event : EntrySet.Entry}

open Discv5.Reseed.RISCV64 (grantFetches grantData nativeCopyObservation)
open Discv5.IDVerify.RISCV64 (observation_within long_instruction_scalar)

open Discv5.LogDistance.RISCV64 (Site)

private def supportedData (site : Site) : Bool :=
  match aesInstruction (site.encoding.width,site.instr) with
  | some (.loadUnsignedWord ..) => false
  | _ => true

private theorem data_sites : sites.all supportedData = true := by
  decide +kernel

private theorem localData {base : Addr} {site : Site} {op : Crypto.AES128CTR.RISCV64.Op}
    (atSite : VirtualLocalAt base s site op)
    (permissions : Reseed.RISCV64.VirtualData layout (setNextPC m (s.advance site.encoding.width).pc) s)
    {a : Access} (data : a ∈ (op.accesses s).drop 1) :
    a.Within layout.observed := by
  have valid := atSite.valid
  have permit := atSite.data
  have hit := List.all_eq_true.mp data_sites site atSite.member
  rw [supportedData, atSite.projection] at hit
  cases op <;> try contradiction
  case core op =>
    cases op <;> try contradiction
    case core op =>
      cases op <;> try contradiction
      case core op =>
        cases op <;> try contradiction
        case scalar i =>
          change a ∈ i.op.accesses s at data
          have ok : ∀ event ∈ i.op.accesses s, event.permitted s.mem = true :=
            fun event mem => permit event (List.mem_cons_of_mem _ mem)
          have validOp : validOperands i.op = true := by
            change validHmac (.scalar i) = true at valid
            simp only [validHmac] at valid
            split at valid
            · rename_i _ _ _ eq
              rw [eq] at data
              contradiction
            · exact valid
          exact observation_within (grantData validOp permissions ok a data)

theorem ScheduledLocal.within {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {base : Addr} {m final : RegisterMachine} {peers code trace}
    (path : ScheduledLocal layout ordinary base m peers code trace final) :
    ∀ a ∈ trace, a.Within layout.observed := by
  induction path with
  | nil => simp
  | @cons before next final peer peers site tail remaining s op _ atSite fetch permissions _ _ _ _ ih =>
    have long := long_instruction_scalar atSite.bits
    intro a member
    rcases List.mem_append.mp member with head | later
    · rcases List.mem_append.mp head with instruction | data
      · exact observation_within (grantFetches fetch atSite.executable atSite.even long _ instruction)
      · exact localData atSite permissions data
    · exact ih _ later



theorem Runtime.localRun.within {tick seg}
    (h : r.localRun tick m s seg n) : Covered layout (wrapperObservations s seg.code) :=
  ScheduledLocal.within h

theorem Runtime.callRun.within {tick edge}
    (h : r.callRun tick m edge n) : Covered layout (fetches edge r.initial.pc) :=
  h.2

end Discv5.RecordChange.RISCV64
