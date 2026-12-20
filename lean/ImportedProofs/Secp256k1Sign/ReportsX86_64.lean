import ImportedProofs.Secp256k1Sign.PublicSuffixX86_64

namespace Discv5.IDSign.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope CallAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length)
open Crypto.X86_64 (Environment Event)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Discv5.IDVerify.X86_64.CallerABI (returnPC leave)
open Discv5.IDVerify.X86_64 (digestSetup)
open Discv5.Imported.Secp256k1Sign.Supplier (status)
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

def CopyReport {outer : BorrowScope} (env : Environment outer) (layout : LinkLayout)
    (a : Authority) (tick tf : Nat) (s before : Cpu) (trace : List InstructionObservation) : Prop :=
  ∃ td tc te domain challenge ephemeral dt ct et rt,
    CopyObserves env s.rip layout a .domain tick td s domain dt ∧
    CopyObserves env s.rip layout a .challenge td tc domain challenge ct ∧
    CopyObserves env s.rip layout a .ephemeral tc te challenge ephemeral et ∧
    CopyObserves env s.rip layout a .destination te tf ephemeral before rt ∧
    trace = dt ++ ct ++ et ++ rt ∧ trace.length ≤ 199 ∧
    ∀ e ∈ trace, CallAccess outer (InstructionObservation.access e)

theorem copies_report {o : BorrowScope} {env : Environment o} {layout : LinkLayout}
    {a : Authority} {tick td tc te tf : Nat} {s u v w before : Cpu} {dt ct et rt : List InstructionObservation}
    (live : s.ms = none)
    (d : CopyStage env s.rip layout a .domain tick td s u)
    (c : CopyStage env s.rip layout a .challenge td tc u v)
    (e : CopyStage env s.rip layout a .ephemeral tc te v w)
    (ds : CopyObserves env s.rip layout a .domain tick td s u dt)
    (cs : CopyObserves env s.rip layout a .challenge td tc u v ct)
    (es : CopyObserves env s.rip layout a .ephemeral tc te v w et)
    (rs : CopyObserves env s.rip layout a .destination te tf w before rt) :
    CopyReport env layout a tick tf s before (dt ++ ct ++ et ++ rt) := by
  refine ⟨td,tc,te,u,v,w,dt,ct,et,rt,ds,cs,es,rs,rfl,?_⟩
  obtain ⟨_,_,_,_,_,_,ld,ad⟩ := ds
  obtain ⟨_,_,_,_,_,_,lc,ac⟩ := cs
  obtain ⟨_,_,_,_,_,_,le,ae⟩ := es
  obtain ⟨_,_,_,_,_,_,lr,ar⟩ := rs
  refine ⟨?_,combined_access (combined_access (combined_access ad ac) ae) ar⟩
  let first : CopyPrefix env s.rip layout a tick s .domain tick s := .start
  have second := CopyPrefix.challenge d
  have third := second.ephemeral c
  have fourth := third.destination e
  have lengths {p : Piece} {k : Nat} {x : Cpu} (h : CopyPrefix env s.rip layout a tick s p k x) :
      (execute p.setup x).regs.rdx.toNat = p.byteCount := by
    change ((execute p.setup x).regs.get .rdx).toNat = _
    rw [(h.pointers live).count]
    cases p <;> decide +kernel
  rw [lengths first] at ld
  rw [lengths second] at lc
  rw [lengths third] at le
  rw [lengths fourth] at lr
  simp only [List.length_append, ld, lc, le, lr, Piece.callTrace, parent_trace_length, List.length_singleton]
  decide +kernel

theorem paired_copies {oa ob : BorrowScope} {ea : Environment oa} {eb : Environment ob}
    {base other : Val} {layout : LinkLayout} {la ra : Authority}
    {tickA td tc te tf tickB ud uc ue uf : Nat} {a b x y z u v w before after : Cpu}
    (d : CopyStage ea base layout la .domain tickA td a x)
    (c : CopyStage ea base layout la .challenge td tc x y)
    (e : CopyStage ea base layout la .ephemeral tc te y z)
    (r : CopyStage ea base layout la .destination te tf z before)
    (d' : CopyStage eb other layout ra .domain tickB ud b u)
    (c' : CopyStage eb other layout ra .challenge ud uc u v)
    (e' : CopyStage eb other layout ra .ephemeral uc ue v w)
    (r' : CopyStage eb other layout ra .destination ue uf w after)
    (rights : ScopedAuthority oa la) (rights' : ScopedAuthority ob ra)
    (la' : a.ms = none) (lb : b.ms = none) (same : PublicInput a b)
    (pc : base = a.rip) (pc' : other = b.rip) :
    ∃ t, CopyReport ea layout la tickA tf a before t ∧ CopyReport eb layout ra tickB uf b after t := by
  subst base other
  have equal := same.pc
  rw [← equal] at d' c' e' r'
  let firstA : CopyPrefix ea a.rip layout la tickA a .domain tickA a := .start
  let firstB : CopyPrefix eb a.rip layout ra tickB b .domain tickB b := .start
  have secondA := CopyPrefix.challenge d
  have secondB := CopyPrefix.challenge d'
  have thirdA := secondA.ephemeral c
  have thirdB := secondB.ephemeral c'
  have fourthA := thirdA.destination e
  have fourthB := thirdB.destination e'
  obtain ⟨dt,ds,ds'⟩ := firstA.paired_next firstB d d' rights rights' la' lb same.pc same
  obtain ⟨ct,cs,cs'⟩ := secondA.paired_next secondB c c' rights rights' la' lb (d.result.pc.trans d'.result.pc.symm) same
  obtain ⟨et,es,es'⟩ := thirdA.paired_next thirdB e e' rights rights' la' lb (c.result.pc.trans c'.result.pc.symm) same
  obtain ⟨rt,rs,rs'⟩ := fourthA.paired_next fourthB r r' rights rights' la' lb (e.result.pc.trans e'.result.pc.symm) same
  refine ⟨_,copies_report la' d c e ds cs es rs,?_⟩
  rw [equal] at d' c' e' ds' cs' es' rs'
  exact copies_report lb d' c' e' ds' cs' es' rs'

end Discv5.IDSign.X86_64
