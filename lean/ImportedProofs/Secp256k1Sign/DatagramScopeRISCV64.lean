import ImportedProofs.Secp256k1Sign.DatagramNativeRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (wrapperObservations scalarTrace)

set_option maxRecDepth 52000
set_option maxHeartbeats 8500000

open LeanRV64D
open Discv5.Reseed.RISCV64 (TranslatedMemory)
variable {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU} {l : LinkLayout}

open Discv5.Reseed.RISCV64 (grantFetches grantData nativeCopyObservation)
open Discv5.IDVerify.RISCV64 (observation_within long_instruction_scalar)

open Discv5.LogDistance.RISCV64 (Site)

private def supportedData (site : Site) : Bool :=
  match aesInstruction (site.encoding.width,site.instr) with
  | some (.loadUnsignedWord ..) => false
  | _ => true

private theorem data_sites : (sites l).all supportedData = true := by
  cases l <;> decide +kernel

private theorem localData {base : Addr} {site : Site} {op : Crypto.AES128CTR.RISCV64.Op}
    (atSite : VirtualLocalAt l base s site op)
    (permissions : Reseed.RISCV64.VirtualData layout (setNextPC m (s.advance site.encoding.width).pc) s)
    {a : Access} (data : a ∈ (op.accesses s).drop 1) :
    a.Within layout.observed := by
  have valid := atSite.valid
  have permit := atSite.data
  have hit := List.all_eq_true.mp (data_sites (l := l)) site atSite.member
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
    (path : ScheduledLocal layout ordinary l base m peers code trace final) :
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

end Discv5.OnDatagram.RISCV64
