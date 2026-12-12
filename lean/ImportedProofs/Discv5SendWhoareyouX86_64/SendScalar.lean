import ImportedProofs.Discv5SendWhoareyouX86_64.ScalarStage

namespace Discv5.SendWhoareyou.X86_64.SendScalar

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Discv5.Reseed.X86_64 (WrapperInstruction wrapperAccesses wrapper_effect)
open Discv5.Action.X86_64 (Access observe)

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def data (e : Access) : List DataAccess :=
  (e.read.toList.map fun (p, n) => ⟨false, p, n⟩) ++ (e.write.toList.map fun (p, n) => ⟨true, p, n⟩)

def admitted (i : Instr) : Bool :=
  match i.op with
  | .mov .q (.reg _ false) (.mem _) | .mov .q (.mem _) (.reg _ false) => true
  | .mov _ (.reg _ false) (.reg _ false) | .mov _ (.reg _ false) (.imm _) => true
  | .bin _ _ (.reg _ false) (.reg _ false) | .bin _ _ (.reg _ false) (.imm _) => true
  | .lea .. | .push .q (.reg _ false) | .pop .q (.reg _ false) | .ret |
     .call (.rel _) | .jcc .. | .jmp (.rel _) => true
  | _ => false

private theorem exact_op {i : Instr} (supported : admitted i = true) (s : Cpu) :
    WrapperInstruction i ∧ wrapperAccesses i s = some (data (observe s i)) := by
  rcases i with ⟨op, len⟩
  cases op with
  | mov size dst src =>
    refine ⟨.inl ⟨ScalarForm.mov size dst src, rfl⟩, ?_⟩
    cases dst
    case' reg d hi => cases hi
    all_goals cases src
    all_goals
      try case' reg r hi => cases hi
    all_goals cases size <;> first | rfl | contradiction
  | bin kind size dst src =>
    refine ⟨.inl ⟨ScalarForm.bin kind size dst src, rfl⟩, ?_⟩
    cases dst
    case' reg d hi => cases hi
    all_goals cases src
    all_goals
      try case' reg r hi => cases hi
    all_goals cases kind <;> first | rfl | contradiction
  | lea sz dst src => exact ⟨.inl ⟨ScalarForm.lea _ _ _, rfl⟩, rfl⟩
  | push size src =>
    cases src <;> cases size <;> simp_all [admitted]
    rename_i r hi
    cases hi <;> simp_all
    exact ⟨.inl ⟨ScalarForm.push _, rfl⟩, rfl⟩
  | pop size dst =>
    cases dst <;> cases size <;> simp_all [admitted]
    rename_i r hi
    cases hi <;> simp_all
    exact ⟨.inl ⟨ScalarForm.pop _, rfl⟩, rfl⟩
  | ret => exact ⟨.inl ⟨ScalarForm.ret, rfl⟩, rfl⟩
  | call dest =>
    cases dest <;> simp_all [admitted]
    exact ⟨.inr ⟨_, rfl⟩, rfl⟩
  | jmp dest =>
    cases dest <;> simp_all [admitted]
    exact ⟨.inl ⟨ScalarForm.jump _, rfl⟩, rfl⟩
  | jcc c delta => exact ⟨.inl ⟨ScalarForm.branch _ _, rfl⟩, rfl⟩
  | _ => contradiction

inductive Body
  | sendPacket | reserveAction

def Body.image : Body → List UInt8
  | .sendPacket => Discv5.SendPacket.x86Image
  | .reserveAction => Discv5.Action.X86_64.image

def Body.offsets : Body → List Nat
  | .sendPacket => Discv5.SendPacket.X86_64.offsets
  | .reserveAction => Discv5.Action.X86_64.offsets

def Body.decode : Body → List UInt8 → Option Instr
  | .sendPacket => Discv5.SendPacket.X86_64.decode
  | .reserveAction => Discv5.Action.X86_64.decode

def Body.memoryImage (body : Body) (base : Val) (mem : Mem) : List UInt8 :=
  (List.range body.image.length).map fun pos => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 pos))

def Body.loaded (body : Body) (base : Val) (mem : Mem) : Prop :=
  body.memoryImage base mem = body.image

def Body.fetch (body : Body) (base : Val) (s : Cpu) : Option Instr :=
  let i := (s.rip - base).toNat
  if i ∈ body.offsets then body.decode ((body.memoryImage base s.mem).drop i) else none

theorem Body.fetch_supported {body : Body} {base : Val} {s : Cpu} {i : Instr}
    (resident : body.loaded base s.mem) (fetched : body.fetch base s = some i) : admitted i = true := by
  have checked : body.offsets.all
      (fun off => (body.decode (body.image.drop off)).any admitted) = true := by
    cases body <;> decide +kernel
  dsimp only [Body.loaded] at resident
  dsimp only [Body.fetch] at fetched
  rw [resident] at fetched
  split at fetched
  · rename_i member
    have admits := List.all_eq_true.mp checked _ member
    rw [fetched] at admits
    exact admits
  · contradiction

theorem Body.memory_overlay {body : Body} {base : Val} {m n : Mem}
    (held : ∀ p < body.image.length, m.read (base + BitVec.ofNat 64 p) = n.read (base + BitVec.ofNat 64 p)) :
    body.memoryImage base m = body.memoryImage base n := by
  apply List.map_congr_left
  intro i inside
  rw [held i (List.mem_range.mp inside)]

inductive Replay (body : Body) (base stop : Val) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Replay body base stop s [] s
  | next {s final : Cpu} {i : Instr} {tail : List Access} :
      s.ms = none → s.rip ≠ stop → body.fetch base s = some i →
      Replay body base stop (X86.step i s) tail final → Replay body base stop s (observe s i :: tail) final

theorem packet_replay {base stop : Val} {s out : Cpu} {trace : List Access}
    (run : Discv5.SendPacket.X86_64.Replay base stop s trace out) :
    Replay .sendPacket base stop s trace out := by
  induction run with
  | done => exact .done _
  | next live notReturn decoded _ ih => exact .next live notReturn decoded ih

theorem action_replay {base stop : Val} {s out : Cpu} {trace : List Access}
    (run : Discv5.Action.X86_64.Replay base stop s trace out) :
    Replay .reserveAction base stop s trace out := by
  induction run with
  | done => exact .done _
  | next live notReturn decoded _ ih => exact .next live notReturn decoded ih

attribute [local irreducible] observe

theorem observe_overlay (s : Cpu) (i : Instr) (m : Mem) :
    observe {s with mem := m} i = observe s i := by
  rcases i with ⟨op, width⟩
  cases op <;> unfold observe <;> rfl

theorem observe_metadata (s : Cpu) (i : Instr) :
    ((observe s i).pc, (observe s i).width) = (s.rip, i.len) := by
  rcases i with ⟨op, width⟩
  cases op
  case' mov size dst src =>
    cases dst
    case' reg _ high => cases high
    all_goals cases src
    all_goals try case' reg _ high => cases high
    all_goals cases size
  case' push size src => cases size
  case' pop size dst => cases size
  case' call dest => cases dest
  all_goals unfold observe; rfl

theorem access_of {scope : BorrowScope} {e : Access}
    (code : ∀ i < e.width, scope.protected (e.pc + BitVec.ofNat 64 i))
    (read : ∀ a n, e.read = some (a, n) → ∀ i < n, scope.protected (a + BitVec.ofNat 64 i))
    (write : ∀ a n, e.write = some (a, n) → ∀ i < n, scope.exclusive (a + BitVec.ofNat 64 i)) :
    CallAccess scope (ReportedAccess e.pc ⟨.ret, e.width⟩ (data e)) := by
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · rintro p (⟨i, hi, rfl⟩ | ⟨access, member, load, i, hi, rfl⟩)
    · exact code i hi
    · simp only [data, List.mem_append, List.mem_map, Option.mem_toList] at member
      rcases member with ⟨⟨addr, n⟩, yes, rfl⟩ | ⟨⟨addr, n⟩, yes, rfl⟩
      · exact read addr n yes i hi
      · contradiction
  · rintro p ⟨access, member, stored, i, hi, rfl⟩
    simp only [data, List.mem_append, List.mem_map, Option.mem_toList] at member
    rcases member with ⟨⟨addr, n⟩, yes, rfl⟩ | ⟨⟨addr, n⟩, yes, rfl⟩
    · contradiction
    · exact write addr n yes i hi

def Footprint (scope : BorrowScope) (e : Access) : Prop :=
  CallAccess scope (ReportedAccess e.pc ⟨.ret, e.width⟩ (data e))

inductive Scheduled (body : Body) (base stop : Val) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Access → Cpu → Prop where
  | nil (tick s) : Scheduled body base stop env tick s [] s
  | next {tick : Nat} {s out : Cpu} {op : Instr} {tail : List Access}
      (live : s.ms = none) (notReturn : s.rip ≠ stop)
      (fetched : body.fetch base {s with mem := env.memory tick s} = some op)
      (writeFrame : ∀ p, ¬ObservedByte (data (observe s op)) true p →
        (X86.step op {s with mem := env.memory tick s}).mem.read p = (env.memory tick s).read p)
      (shape : WrapperInstruction op)
      (form : wrapperAccesses op s = some (data (observe s op)))
      (authorized : CallAccess scope (ReportedAccess s.rip op (data (observe s op))))
      (race : ¬DataRace (ReportedAccess s.rip op (data (observe s op))) (env.event tick s))
      (later : Scheduled body base stop env (tick + 1) (X86.step op {s with mem := env.memory tick s}) tail out) :
      Scheduled body base stop env tick s (observe s op :: tail) out

theorem Replay.stable {body : Body} {base stop : Val} {s out : Cpu} {trace : List Access} {scope : BorrowScope}
    (run : Replay body base stop s trace out) (env : Environment scope)
    (resident : body.loaded base s.mem)
    (codeShared : ∀ i < body.image.length, scope.protected (base + BitVec.ofNat 64 i))
    (codeImmutable : ∀ i < body.image.length, ¬scope.exclusive (base + BitVec.ofNat 64 i))
    (grants : ∀ e ∈ trace, Footprint scope e)
    (tick : Nat) (m : Mem) (held : KeepsBorrowed scope s.mem.read m.read) :
    ∃ mem, Scheduled body base stop env tick {s with mem := m} trace {out with mem := mem} ∧
      KeepsBorrowed scope out.mem.read mem.read ∧ body.loaded base out.mem := by
  induction run generalizing tick m with
  | done => exact ⟨m, .nil _ _, held, resident⟩
  | @next s out op tail live stopAt fetched later ih =>
    let current := {s with mem := m}
    let incoming := env.memory tick current
    have preserves : KeepsBorrowed scope s.mem.read incoming.read := held.trans (env.keeps tick current)
    have imageEq : body.memoryImage base incoming = body.memoryImage base s.mem :=
      Body.memory_overlay (fun i within => preserves _ (codeShared i within))
    have actualFetch : body.fetch base {current with mem := incoming} = some op := by
      simpa only [Body.fetch, imageEq] using fetched
    have supported := Body.fetch_supported resident fetched
    obtain ⟨mode, observed⟩ := exact_op supported s
    have borrowed : CallAccess scope (ReportedAccess s.rip op (data (observe s op))) := by
      have grant := grants _ List.mem_cons_self
      obtain ⟨pc, width⟩ := Prod.mk.inj (observe_metadata s op)
      unfold Footprint at grant
      rw [pc, width] at grant
      exact grant
    have reads : ReadsAgree (data (observe s op)) s.mem incoming := by
      intro p byte
      exact preserves p (borrowed.1 p (.inr byte))
    obtain ⟨effect, touches, changed, actual⟩ := wrapper_effect mode live observed reads
    have stays : body.loaded base (X86.step op s).mem := by
      unfold Body.loaded at *
      rw [← resident]
      apply Body.memory_overlay
      intro i within
      rw [changed]
      exact effect.frame _ _ (fun changed => codeImmutable i within (borrowed.2.1 _ (touches _ changed)))
    have stable : KeepsBorrowed scope (X86.step op s).mem.read (effect.apply incoming).read := by
      rw [changed]
      exact effect.keeps preserves
    obtain ⟨finalMem, remaining, preserved, finalCode⟩ :=
      ih stays (fun e h => grants e (List.mem_cons_of_mem _ h)) (tick + 1) _ stable
    have race := borrow_accesses_race_free scope _ _ borrowed (env.permitted tick current)
    have execution : Scheduled body base stop env tick current (observe current op :: tail)
        {out with mem := finalMem} := by
      refine .next live stopAt actualFetch ?_ mode ?_ ?_ ?_ ?_
      · intro p outside
        rw [observe_overlay] at outside
        rw [actual]
        exact effect.frame _ _ (fun written => outside (touches p written))
      · rw [observe_overlay, Discv5.Reseed.X86_64.wrapperAccesses_replace]
        exact observed
      · rw [observe_overlay]
        exact borrowed
      · rw [observe_overlay]
        exact race
      · rw [actual]
        exact remaining
    rw [observe_overlay] at execution
    exact ⟨finalMem, execution, preserved, finalCode⟩

theorem Replay.frame {body : Body} {base stop : Val} {s out : Cpu} {trace : List Access} {scope : BorrowScope}
    (run : Replay body base stop s trace out) (resident : body.loaded base s.mem)
    (codeImmutable : ∀ i < body.image.length, ¬scope.exclusive (base + BitVec.ofNat 64 i))
    (grants : ∀ e ∈ trace, Footprint scope e) :
    ∀ p, ¬scope.exclusive p → out.mem.read p = s.mem.read p := by
  induction run with
  | done => exact fun _ _ => rfl
  | @next s out op tail live stopAt fetched later ih =>
    have supported := Body.fetch_supported resident fetched
    obtain ⟨mode, observed⟩ := exact_op supported s
    have borrowed : CallAccess scope (ReportedAccess s.rip op (data (observe s op))) := by
      have grant := grants _ List.mem_cons_self
      obtain ⟨pc, width⟩ := Prod.mk.inj (observe_metadata s op)
      unfold Footprint at grant
      rw [pc, width] at grant
      exact grant
    obtain ⟨effect, touches, changed, _⟩ := wrapper_effect (m := s.mem) mode live observed (fun _ _ => rfl)
    have frame (p : Val) (outside : ¬scope.exclusive p) : (X86.step op s).mem.read p = s.mem.read p := by
      rw [changed]
      exact effect.frame _ _ (fun written => outside (borrowed.2.1 _ (touches _ written)))
    have stays : body.loaded base (X86.step op s).mem := by
      unfold Body.loaded at *
      rw [← resident]
      exact Body.memory_overlay (fun i within => frame _ (codeImmutable i within))
    intro p outside
    exact (ih stays (fun e h => grants e (List.mem_cons_of_mem _ h)) p outside).trans (frame p outside)

end Discv5.SendWhoareyou.X86_64.SendScalar
