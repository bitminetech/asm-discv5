import ImportedProofs.Discv5SendWhoareyouX86_64.Completion

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64

def noPeers (scope : BorrowScope) : Environment scope where
  memory _ s := s.mem
  event _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  keeps _ _ _ _ := rfl
  permitted _ _ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

def Serial (p : Program) (actual : Nat) (s out : Cpu) (trace : List NativeEvent) : Prop :=
  Complete p (noPeers (p.scope s actual)) s out trace

theorem Serial.reference {p : Program} {a : Authority} {actual : Nat} {s out : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) (links : LinkedTexts p)
    {trace : List NativeEvent} (run : Serial p actual s out trace) :
    publication s out challenge := (entry.correct links run).2.2.1

theorem Serial.abi {p : Program} {a : Authority} {actual : Nat} {s out : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) (links : LinkedTexts p)
    {trace : List NativeEvent} (run : Serial p actual s out trace) :
    Returned s out := (entry.correct links run).2.1

theorem Serial.effects {p : Program} {a : Authority} {actual : Nat} {s out : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) (links : LinkedTexts p)
    {trace : List NativeEvent} (run : Serial p actual s out trace) :
    PlatformEffects s out := (entry.correct links run).2.2.2

theorem Serial.disclosure {p : Program} {actual : Nat} {s out : Cpu} {trace : List NativeEvent}
    (run : Serial p actual s out trace) :
    ∀ x, ¬(p.scope s actual).exclusive x → out.mem.read x = s.mem.read x :=
  fun x outside => run.1.unwritten x (fun _ _ => rfl)
    (fun e hit wrote => outside ((run.1.ownership e hit).2.1 x wrote))

theorem Serial.terminates {p : Program} {a : Authority} {actual : Nat} {s : Cpu} {challenge : Challenge}
    (entry : Entry p a actual s challenge) (links : LinkedTexts p) :
    ∃ out trace, Serial p actual s out trace ∧ trace.length ≤ bound ∧
      ∀ other trace', Serial p actual s other trace' → other = out ∧ trace' = trace := by
  obtain ⟨out, trace, run, cost, _, _, _⟩ := entry.complete links (noPeers (p.scope s actual))
  exact ⟨out, trace, run, cost,
    fun _ _ other => other.1.unique links run.1 other.2 run.2⟩

end Discv5.SendWhoareyou.X86_64
