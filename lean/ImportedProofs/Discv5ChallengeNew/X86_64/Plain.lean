import ImportedProofs.Discv5ChallengeNew.X86_64.LinearReplay
import ImportedProofs.Discv5ChallengeNew.X86_64.Clock
import ImportedProofs.Discv5ChallengeNew.X86_64.Fields
import ImportedProofs.Discv5ChallengeNew.X86_64.Return

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64

inductive Plain where
  | move (dst src : GPR)
  | pointer (dst src : GPR) (displacement : Val) (length : Nat)
  | literal (dst : GPR) (value : Val)
  | reserve
  | release
  | increment
  | protocol

def Plain.instruction : Plain → Instr
  | .move dst src => _root_.Discv5.ChallengeNew.X86_64.move dst src
  | .pointer dst src displacement length => _root_.Discv5.ChallengeNew.X86_64.pointer dst src displacement length
  | .literal dst value => _root_.Discv5.ChallengeNew.X86_64.literal dst value
  | .reserve => _root_.Discv5.ChallengeNew.X86_64.reserve
  | .release => _root_.Discv5.ChallengeNew.X86_64.release
  | .increment => _root_.Discv5.ChallengeNew.X86_64.increment
  | .protocol => protocolSource

theorem Plain.supported (form : Plain) : ScalarLeaf form.instruction := by
  cases form with
  | move dst src => exact ⟨.mov .q (.reg dst) (.reg src), rfl⟩
  | pointer dst src disp len => exact ⟨.lea .q dst {base := some src, disp := disp}, rfl⟩
  | literal dst value => exact ⟨.mov .d (.reg dst) (.imm value), rfl⟩
  | reserve => exact ⟨.bin .sub .q (.reg .rsp) (.imm 8), rfl⟩
  | release => exact ⟨.bin .add .q (.reg .rsp) (.imm 8), rfl⟩
  | increment => exact ⟨.count true .q (.reg .rax), rfl⟩
  | protocol => exact ⟨.lea .q .rsi {ripRel := true, disp := -0x1539#64}, rfl⟩

theorem Plain.noData (form : Plain) (s : Cpu) :
    Random.X86_64.accesses form.instruction s = some [] := by cases form <;> rfl

theorem Plain.retired (form : Plain) (s : Cpu) (live : s.ms = none) :
    let t := step form.instruction s
    t.rip = s.rip + BitVec.ofNat 64 form.instruction.len ∧
      t.ms = none ∧ t.flags.df = s.flags.df := by
  cases form <;> simp only [Plain.instruction]
  · rw [step_move _ live]; exact ⟨rfl, live, rfl⟩
  · rw [step_pointer _ live]; exact ⟨rfl, live, rfl⟩
  · rw [step_literal _ live]; exact ⟨rfl, live, rfl⟩
  · rw [step_reserve _ live]; exact ⟨rfl, live, rfl⟩
  · rw [step_release _ live]; exact ⟨rfl, live, rfl⟩
  · rw [step_increment _ live]; exact ⟨rfl, live, rfl⟩
  · rw [step_protocolSource _ live]; exact ⟨rfl, live, rfl⟩

def Plain.endOffset (forms : List Plain) (offset : Nat) : Nat :=
  forms.foldl (fun off form => off + form.instruction.len) offset

def Plain.Valid : Nat → List Plain → Prop
  | _, [] => True
  | off, form :: rest =>
    off ∈ offsets ∧ off + form.instruction.len ≤ extent ∧ off < extent ∧
    fetchAt off = some form.instruction ∧ Valid (off + form.instruction.len) rest

instance (off : Nat) (forms : List Plain) : Decidable (Plain.Valid off forms) := by
  induction forms generalizing off with
  | nil => exact isTrue trivial
  | cons form tail next =>
    have := next (off + form.instruction.len)
    unfold Plain.Valid
    infer_instance

def atOffset (base : Val) (off : Nat) (op : Instr) (data : List Crypto.ARM64.Imported.DataAccess) : Event :=
  (base + BitVec.ofNat 64 off, op, data)

def Plain.events (base : Val) : Nat → List Plain → List Event
  | _, [] => []
  | off, op :: tail => atOffset base off op.instruction [] ::
      events base (off + op.instruction.len) tail

theorem Plain.precise_block {s v : Cpu} {sha d a} {off : Nat} (entry : Entry s sha d a)
    (forms : List Plain) (phase : WrapperPlacement (s := s) sha v off)
    (code : Plain.Valid off forms) :
    let t := executeLinear (forms.map Plain.instruction) v
    wrapperFrames s sha v t (Plain.events s.rip off forms) ∧
      WrapperPlacement (s := s) sha t (Plain.endOffset forms off) := by
  induction forms generalizing v off with
  | nil => exact ⟨⟨.nil _, by simp [Random.X86_64.Audited, Plain.events]⟩, phase⟩
  | cons op tail next =>
    obtain ⟨listed, fits, actual, decoded, more⟩ := code
    obtain ⟨point, alive, direction⟩ := op.retired v phase.live
    obtain ⟨step, after⟩ := wrapper_no_data entry phase listed fits actual decoded op.supported
      (op.noData v) point alive direction
    obtain ⟨rest, placed⟩ := next after more
    refine ⟨?_, placed⟩
    simpa only [Plain.events, atOffset, ← phase.pc] using step.append rest

theorem Plain.block {s v : Cpu} {sha d a} {off : Nat} (entry : Entry s sha d a)
    (forms : List Plain) (phase : WrapperPlacement (s := s) sha v off)
    (code : Plain.Valid off forms) :
    let t := executeLinear (forms.map Plain.instruction) v
    ∃ events, wrapperFrames s sha v t events ∧
      WrapperPlacement (s := s) sha t (Plain.endOffset forms off) := by
  obtain ⟨path, last⟩ := precise_block entry forms phase code
  exact ⟨_, path, last⟩

end Discv5.ChallengeNew.X86_64
