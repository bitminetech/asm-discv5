import ImportedProofs.Secp256k1Sign.RecordGuaranteesRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}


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
    {linked : LinkLayout} {base : Addr} {m final : RegisterMachine} {peers code trace}
    (path : ScheduledLocal layout ordinary linked base m peers code trace final) :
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



structure Visible (layout : TranslatedMemory) (p : Placement) : Prop where
  exec : ∀ q, p.executable q → layout.observed q
  read : ∀ q, p.readable q → layout.observed q
  write : ∀ q, p.writable q → layout.observed q

def Covered (layout : TranslatedMemory) (trace : List Access) :=
  ∀ a ∈ trace, a.Within layout.observed

theorem Covered.join {xs ys} (a : Covered layout xs) (b : Covered layout ys) :
    Covered layout (xs ++ ys) :=
  fun q h => (List.mem_append.mp h).elim (a q) (b q)

theorem Covered.flat {α : Type} {xs : List α} {f : α → List Access}
    (h : ∀ e ∈ xs, Covered layout (f e)) : Covered layout (xs.flatMap f) := by
  intro a ha
  obtain ⟨e,inTrace,seen⟩ := List.mem_flatMap.mp ha
  exact h e inTrace a seen

def sequenceAccess (e : RLPUInt.RISCV64.Access) :=
  nativeCopyObservation ⟨e.pc,e.granules,none,e.write.map Prod.fst⟩

def headerAccess (e : RLPHeader.RISCV64.Access) :=
  nativeCopyObservation ⟨e.pc,e.granules,none,e.write.map Prod.fst⟩

def fieldAccess (e : RLPBytes.RISCV64.Access) :=
  nativeCopyObservation ⟨e.pc,e.granules,e.read,e.write.map Prod.fst⟩

private theorem byte_seen {a : Addr} (seen : layout.observed a) :
    (Access.read a .byte).Within layout.observed ∧ (Access.write a .byte).Within layout.observed := by
  constructor <;> intro i hi <;> change i < 1 at hi <;> have : i = 0 := by omega
  all_goals subst i; simpa using seen

theorem Visible.granules (v : Visible layout p) {pc : Addr} {gs : List (Addr × Nat)}
    {r : Option Addr} {w : Option (Addr × BitVec 8)}
    (code : ∀ g ∈ gs, ∀ j < g.2, p.executable (g.1 + BitVec.ofNat 64 j))
    (read : ∀ q, r = some q → p.readable q)
    (write : ∀ q b, w = some (q,b) → p.writable q) :
    Covered layout (nativeCopyObservation ⟨pc,gs,r,w.map Prod.fst⟩) := by
  unfold nativeCopyObservation
  refine Covered.join (Covered.join ?_ ?_) ?_
  · intro a ha
    obtain ⟨g,hit,rfl⟩ := List.mem_map.mp ha
    exact fun j hj => v.exec _ (code g hit j hj)
  · cases r with
    | none => simp [Covered]
    | some q =>
      intro a ha
      simp at ha
      subst a
      exact (byte_seen (v.read _ (read q rfl))).1
  · cases w with
    | none => simp [Covered]
    | some pair =>
      obtain ⟨q,b⟩ := pair
      intro a ha
      simp at ha
      subst a
      exact (byte_seen (v.write _ (write q b rfl))).2

theorem EncodedSequence.covered {trace} (run : EncodedSequence (storeLayout p) l x m u trace)
    (v : Visible layout p) : Covered layout (trace.flatMap sequenceAccess) := by
  refine Covered.flat fun e he => ?_
  obtain ⟨_,code,out⟩ := run.safe e he
  exact v.granules (fun g hg => (code g hg).2) (by simp) (fun q b hb => (out q b hb).2)

theorem EncodedHeader.covered {trace base len} (run : EncodedHeader (storeLayout p) base len m u trace)
    (v : Visible layout p) : Covered layout (trace.flatMap headerAccess) := by
  refine Covered.flat fun e he => ?_
  obtain ⟨_,code,out⟩ := run.safe e he
  exact v.granules (fun g hg => (code g hg).2) (by simp) (fun q b hb => (out q b hb).2)

theorem EncodedField.covered {trace base bs} (run : EncodedField p base bs m u trace)
    (v : Visible layout p) : Covered layout (trace.flatMap fieldAccess) := by
  refine Covered.flat fun e he => ?_
  obtain ⟨_,code,src,out⟩ := run.safe e he
  exact v.granules (fun g hg => (code g hg).2) (fun q hq => (src q hq).2)
    (fun q b hb => (out q b hb).2)

theorem Transfer.covered {base mem bs trace} (run : Transfer layout p base m u mem bs trace plan tick)
    (v : Visible layout p) : Covered layout (trace.flatMap nativeCopyObservation) := by
  intro a ha
  have granted := Reseed.RISCV64.copyObservation_safe run.admitted run.call a ha
  cases a with
  | fetch q width => exact fun j hj => v.exec _ (granted.2 j hj)
  | read q width =>
    obtain ⟨rfl,_,r⟩ := granted
    exact (byte_seen (v.read q r)).1
  | write q width =>
    obtain ⟨rfl,_,w⟩ := granted
    exact (byte_seen (v.write q w)).2

end Discv5.RecordBuild.RISCV64
