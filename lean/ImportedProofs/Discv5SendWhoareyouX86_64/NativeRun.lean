import ImportedProofs.Discv5SendWhoareyouX86_64.Execute

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset)
open Discv5.Reseed.X86_64 (wrapperAccesses)

inductive Text
  | caller | copy | mask | packet | action | zero
  deriving DecidableEq

def Text.region (p : Program) : Text → Region
  | .caller => ⟨p.base, extent⟩
  | .copy => ⟨p.copy, 9⟩
  | .mask => ⟨p.ctr, literalsOffset⟩
  | .packet => ⟨p.send, 110⟩
  | .action => ⟨Discv5.SendPacket.X86_64.actionPC p.send, 100⟩
  | .zero => ⟨Discv5.SendPacket.X86_64.zeroPC p.send, 11⟩

theorem disjoint_of_order {a b : Region}
    (h : a.base.toNat + a.bytes ≤ b.base.toNat ∨ b.base.toNat + b.bytes ≤ a.base.toNat) :
    a.Disjoint b := by
  intro x both
  have ⟨⟨al, au⟩, bl, bu⟩ := both
  rcases h with earlier | later <;> omega

structure LinkedTexts (p : Program) : Prop where
  copyAlias : Discv5.SendPacket.X86_64.copyPC p.send = p.copy
  valid : ∀ text : Text, (text.region p).Valid
  separated : ∀ l r : Text, l ≠ r → (l.region p).Disjoint (r.region p)

inductive Decoder
  | caller | copy | mask (routine : CtrRoutine) | body (kind : SendScalar.Body) | zero

def Decoder.text : Decoder → Text
  | .caller => .caller
  | .copy => .copy
  | .mask _ => .mask
  | .body .sendPacket => .packet
  | .body .reserveAction => .action
  | .zero => .zero

def Decoder.fetch (p : Program) (s : Cpu) : Decoder → Option Instr
  | .caller => Discv5.SendWhoareyou.X86_64.fetch p.base p.words s
  | .copy => Discv5.Copy.X86_64.fetch p.copy s
  | .mask routine => routine.fetch p.ctr s
  | .body kind => kind.fetch (SendPath.bodyAddress p.send kind) s
  | .zero => Discv5.Zero.X86_64.fetch (Discv5.SendPacket.X86_64.zeroPC p.send) s

def Decoder.observe (decoder : Decoder) (s : Cpu) (op : Instr) : Option AccessEvent :=
  match decoder with
  | .caller => (wrapperAccesses op s).map (ReportedAccess s.rip op)
  | .copy => some (CopySchedule.Accesses (Discv5.Copy.X86_64.observe s op))
  | .mask _ => (ctrAccesses s op).map (ReportedAccess s.rip op)
  | .body _ => some (ReportedAccess s.rip op (SendScalar.data (Discv5.Action.X86_64.observe s op)))
  | .zero => some (ZeroSchedule.Accesses (Discv5.Zero.X86_64.observe s op))

theorem Decoder.site {p : Program} {s : Cpu} {decoder : Decoder} {op : Instr}
    (loaded : decoder.fetch p s = some op) : ∃ i < (decoder.text.region p).bytes,
      s.rip = (decoder.text.region p).base + BitVec.ofNat 64 i := by
  have atDelta (base : Val) : s.rip = base + BitVec.ofNat 64 (s.rip - base).toNat :=
    (address_reconstruct base s.rip).symm
  cases decoder with
  | caller =>
    obtain ⟨_, accepted, _⟩ := Option.bind_eq_some_iff.mp loaded
    have member : (s.rip - p.base).toNat ∈ offsets := by
      by_contra miss
      simp only [guard, miss, if_false] at accepted
      cases accepted
    have all : offsets.all (fun n => decide (n < extent)) = true := by decide +kernel
    exact ⟨_, of_decide_eq_true (List.all_eq_true.mp all _ member), atDelta _⟩
  | copy =>
    change Discv5.Copy.X86_64.fetch p.copy s = _ at loaded
    unfold Discv5.Copy.X86_64.fetch at loaded
    dsimp only at loaded
    split at loaded
    swap
    · contradiction
    rename_i member
    have all : Discv5.Copy.X86_64.offsets.all (fun n => decide (n < 9)) = true := by decide +kernel
    exact ⟨_, of_decide_eq_true (List.all_eq_true.mp all _ member), atDelta _⟩
  | mask routine =>
    obtain ⟨i, bound, pc⟩ := ctr_fetch_position (show routine.fetch p.ctr s = _ from loaded)
    have fit := ctr_routine_bound routine
    exact ⟨routine.offset + i, by change routine.offset + i < literalsOffset; omega, pc⟩
  | body kind =>
    change kind.fetch (SendPath.bodyAddress p.send kind) s = _ at loaded
    unfold SendScalar.Body.fetch at loaded
    dsimp only at loaded
    split at loaded
    swap
    · contradiction
    rename_i member
    have check : kind.offsets.all (fun n => decide (n < kind.image.length)) = true := by
      cases kind <;> decide +kernel
    have fit := of_decide_eq_true (List.all_eq_true.mp check _ member)
    cases kind <;> exact ⟨_, fit, atDelta _⟩
  | zero =>
    change Discv5.Zero.X86_64.fetch (Discv5.SendPacket.X86_64.zeroPC p.send) s = _ at loaded
    unfold Discv5.Zero.X86_64.fetch at loaded
    dsimp only at loaded
    split at loaded
    swap
    · contradiction
    rename_i member
    have all : Discv5.Zero.X86_64.offsets.all (fun n => decide (n < 11)) = true := by decide +kernel
    exact ⟨_, of_decide_eq_true (List.all_eq_true.mp all _ member), atDelta _⟩

theorem Decoder.text_contains {p : Program} {s : Cpu} {decoder : Decoder} {op : Instr}
    (links : LinkedTexts p) (loaded : decoder.fetch p s = some op) :
    (decoder.text.region p).Contains s.rip := by
  obtain ⟨i, fits, pc⟩ := decoder.site loaded
  rw [pc]
  exact caller_region_contains_offset _ (links.valid decoder.text) _ fits

theorem Entry.return_outside_text {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) (links : LinkedTexts p)
    {decoder : Decoder} {op : Instr} (read : decoder.fetch p current = some op) :
    current.rip ≠ s.mem.readSize .q s.regs.rsp := by
  have hit := Decoder.text_contains links read
  intro same
  apply entry.returnOutside.1
  rw [← same]
  cases decoder with
  | caller => exact .inl hit
  | copy => exact .inr (.inl hit)
  | mask routine =>
    obtain ⟨i, within, position⟩ := ctr_fetch_position (show routine.fetch p.ctr current = some op from read)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at position
    exact .inr (.inr (.inl ⟨routine, i, within, position⟩))
  | body kind =>
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    cases kind with
    | sendPacket => exact ⟨⟨p.send, 110⟩, by simp [SendNative.codeRegions], hit⟩
    | reserveAction => exact ⟨⟨Discv5.SendPacket.X86_64.actionPC p.send, 100⟩,
        by simp [SendNative.codeRegions], hit⟩
  | zero => exact .inr (.inr (.inr (.inr (.inl
      ⟨⟨Discv5.SendPacket.X86_64.zeroPC p.send, 11⟩, by simp [SendNative.codeRegions], hit⟩))))

theorem Decoder.unique {p : Program} {s observed : Cpu} {d e : Decoder} {i j : Instr} {x y : AccessEvent}
    (links : LinkedTexts p) (fi : d.fetch p s = some i) (fj : e.fetch p s = some j)
    (oi : d.observe observed i = some x) (oj : e.observe observed j = some y) :
    i = j ∧ x = y := by
  have group : d.text = e.text := by
    by_contra split
    exact links.separated _ _ split _ ⟨Decoder.text_contains links fi, Decoder.text_contains links fj⟩
  have same (h : d = e) : i = j ∧ x = y := by
    subst e
    obtain rfl := Option.some.inj (fi.symm.trans fj)
    exact ⟨rfl, Option.some.inj (oi.symm.trans oj)⟩
  cases d <;> cases e
  all_goals first
    | exact same rfl
    | exact False.elim (Text.noConfusion group)
    | skip
  case mask.mask r u =>
    obtain rfl := ctr_fetch_unique (show r.fetch p.ctr s = _ from fi) (show u.fetch p.ctr s = _ from fj)
    exact ⟨rfl, Option.some.inj (oi.symm.trans oj)⟩
  case body.body l r =>
    cases l <;> cases r
    all_goals first | exact same rfl | exact False.elim (Text.noConfusion group)
  all_goals cases ‹SendScalar.Body› <;> exact False.elim (Text.noConfusion group)

def Decoder.known (decoder : Decoder) (s : Cpu) (op : Instr) : Prop :=
  match decoder with
  | .caller => Discv5.Reseed.X86_64.WrapperInstruction op
  | .copy => op ∈ Discv5.Copy.X86_64.instructions
  | .mask _ => CtrLocalForm op
  | .body _ => Discv5.Reseed.X86_64.WrapperInstruction op ∧
      wrapperAccesses op s = some (SendScalar.data (Discv5.Action.X86_64.observe s op))
  | .zero => op ∈ Discv5.Zero.X86_64.instructions

structure NativeEvent where
  pc : Val
  op : Instr
  accesses : AccessEvent

inductive NativeRun (p : Program) {scope : BorrowScope} (env : Environment scope) (stop : Val) :
    Nat → Cpu → List NativeEvent → Cpu → Prop where
  | nil (tick s) : NativeRun p env stop tick s [] s
  | step {tick : Nat} {s out : Cpu} {decoder : Decoder} {op : Instr} {access : AccessEvent}
      {tail : List NativeEvent}
      (live : s.ms = none) (beforeReturn : s.rip ≠ stop)
      (fetched : decoder.fetch p {s with mem := env.memory tick s} = some op)
      (observed : decoder.observe s op = some access) (supported : decoder.known s op)
      (frame : ∀ x, ¬access.writes x →
        (X86.step op {s with mem := env.memory tick s}).mem.read x = (env.memory tick s).read x)
      (ownership : CallAccess scope access) (safe : ¬DataRace access (env.event tick s))
      (later : NativeRun p env stop (tick + 1) (X86.step op {s with mem := env.memory tick s}) tail out) :
      NativeRun p env stop tick s (⟨s.rip, op, access⟩ :: tail) out

theorem NativeRun.append {p : Program} {scope : BorrowScope} {env : Environment scope} {stop : Val}
    {tick : Nat} {s middle out : Cpu} {first second : List NativeEvent}
    (prefixRun : NativeRun p env stop tick s first middle)
    (suffixRun : NativeRun p env stop (tick + first.length) middle second out) :
    NativeRun p env stop tick s (first ++ second) out := by
  induction prefixRun with
  | nil => exact suffixRun
  | @step tick s middle d op a tail live before fetched observed supported frame owned safe ran ih =>
    refine .step live before fetched observed supported frame owned safe ?_
    apply ih
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using suffixRun

theorem NativeRun.unique {p : Program} {scope : BorrowScope} {env : Environment scope} {stop : Val}
    {tick : Nat} {s out other : Cpu} {events trace : List NativeEvent}
    (links : LinkedTexts p)
    (first : NativeRun p env stop tick s events out) (second : NativeRun p env stop tick s trace other)
    (returned : out.rip = stop) (returned' : other.rip = stop) :
    out = other ∧ events = trace := by
  induction first generalizing trace other with
  | nil =>
    cases second with
    | nil => exact ⟨rfl, rfl⟩
    | step _ beforeReturn => exact (beforeReturn returned).elim
  | step live beforeReturn fetched observed _ _ _ _ later ih =>
    cases second with
    | nil => exact (beforeReturn returned').elim
    | step _ _ f o _ _ _ _ rest =>
      obtain ⟨sameOp, sameAccess⟩ := Decoder.unique links fetched f observed o
      cases sameOp
      cases sameAccess
      obtain ⟨rfl, rfl⟩ := ih rest returned returned'
      exact ⟨rfl, rfl⟩

end Discv5.SendWhoareyou.X86_64
