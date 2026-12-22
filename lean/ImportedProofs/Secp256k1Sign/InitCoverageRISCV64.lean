import ImportedProofs.Secp256k1Sign.InitNativePairRISCV64
import ImportedProofs.Secp256k1Sign.InitNativeEffectsRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (PeerPlatform VirtualState PeerWrite PeerLocalPath)
open Discv5.RecordChange.RISCV64 (Projected projection)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 57000
set_option maxHeartbeats 4900000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t u v : CPU} {a b : Config} {m n : RegisterMachine} {d : Fn} {e : Edge}
variable {q : Boot g label a} {xs : History} {ys : Callees}

open LeanRV64D
open Discv5.Reseed.RISCV64 (TranslatedMemory)
variable {layout : TranslatedMemory} {l : LinkLayout}

open Discv5.Reseed.RISCV64 (grantFetches grantData nativeCopyObservation)
open Discv5.IDVerify.RISCV64 (observation_within long_instruction_scalar)

open Discv5.LogDistance.RISCV64 (Site)

private def supportedData (site : Site) : Bool :=
  match aesInstruction (site.encoding.width,site.instr) with
  | some (.loadUnsignedWord ..) => false
  | _ => true

private theorem data_sites (l : LinkLayout) : (sites l).all supportedData = true := by
  cases l <;> decide +kernel

private theorem localData {base : Addr} {site : Site} {op : Crypto.AES128CTR.RISCV64.Op}
    (atSite : VirtualLocalAt l base s site op)
    (permissions : Reseed.RISCV64.VirtualData layout (setNextPC m (s.advance site.encoding.width).pc) s)
    {a : Access} (data : a ∈ (op.accesses s).drop 1) :
    a.Within layout.observed := by
  have valid := atSite.valid
  have permit := atSite.data
  have hit := List.all_eq_true.mp (data_sites l) site atSite.member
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

theorem Trail.within (run : Trail q xs ys s m) :
    ∀ row ∈ xs, ∀ event ∈ events p.link a row.2 row.1, event.Within p.layout.observed := by
  induction run with
  | start => simp
  | localStep _ _ _ _ ran _ _ ih =>
    intro row mem
    rcases List.mem_append.mp mem with prev | last
    · exact ih row prev
    obtain rfl := List.mem_singleton.mp last
    obtain ⟨_,_,seen⟩ := ran
    exact seen.within
  | @call xs ys s m e entry child t n _ pc jump _ _ _ _ ih =>
    intro row mem
    rcases List.mem_append.mp mem with prev | last
    · exact ih row prev
    obtain rfl := List.mem_singleton.mp last
    have loc : Located p q.cpu a s (.call e) := pc
    change ∀ event ∈ events p.link a s (.call e), event.Within p.layout.observed
    rw [loc.call_events]
    exact jump.2.2

theorem Followed.within {j ev calls} (h : Followed q j ev calls) :
    ∀ e ∈ observations p.link j a, e.Within p.layout.observed := by
  obtain ⟨m,run⟩ := h.reached
  intro e hit
  obtain ⟨r,member,fetched⟩ := List.mem_flatMap.mp hit
  exact run.within (r,j r) (List.mem_map.mpr ⟨r,member,rfl⟩) _ fetched

end Discv5.Init.RISCV64
