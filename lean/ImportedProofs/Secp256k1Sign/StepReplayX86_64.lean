import ImportedProofs.Secp256k1Sign.StepVisitFetchX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000


open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (DataGrants LocalForm localAccesses local_memory_effect)
open Crypto.ARM64.Imported (DataAccess)

def Fetched (exec : Word → Prop) (s : Cpu) (i : Instr) :=
  (∀ k < i.len, let a := s.rip + BitVec.ofNat 64 k
    canonical a = true ∧ exec a) ∧
  decodeChunk (readInstruction s.mem s.rip i.len) = some i

variable {l : LinkLayout} {base : Word} {s t u : Cpu} {A : Authority}
  {xs ys : List Instr} {tr tr' : List Crypto.X86_64.Event}

theorem Installed.instruction {exec : Word → Prop} (h : Installed l exec base s)
    {i : Instr} {n : Nat} (pc : s.rip = base + BitVec.ofNat 64 n)
    (hit : decodeAt l n = some i) : Fetched exec s i := by
  rw [Fetched,pc]
  exact h.fetch hit

/-- The step clock uses a register-only unsigned conditional move. -/
def replayForm (i : Instr) : Prop :=
  LocalForm i ∨ i = ⟨.cmov .b .q .rax (.reg .rcx),4⟩

inductive Replay (A : Authority) : Cpu → List Instr → List Crypto.X86_64.Event → Cpu → Prop where
  | nil (s : Cpu) : Replay A s [] [] s
  | next {s t : Cpu} {i : Instr} {xs : List Instr} {tr : List Crypto.X86_64.Event} {data : List DataAccess}
      (live : s.ms = none) (fetch : Fetched A.executable s i) (form : replayForm i)
      (seen : localAccesses s i = some data) (allowed : PermittedAccesses A s i data)
      (later : Replay A (step i s) xs tr t) :
      Replay A s (i :: xs) ((s.rip,i,data) :: tr) t

theorem Replay.length (h : Replay A s xs tr t) : tr.length = xs.length := by
  induction h with
  | nil => rfl
  | next _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

theorem Replay.append (h : Replay A s xs tr t) (g : Replay A t ys tr' u) :
    Replay A s (xs ++ ys) (tr ++ tr') u := by
  induction h with
  | nil => exact g
  | next live fetch form seen allowed _ ih => exact .next live fetch form seen allowed (ih g)

theorem Installed.after (h : Installed l A.executable base s)
    (sep : ∀ p, A.executable p → ¬A.writable p) {i : Instr} {data : List DataAccess}
    (live : s.ms = none) (form : LocalForm i) (seen : localAccesses s i = some data)
    (allowed : PermittedAccesses A s i data) : Installed l A.executable base (step i s) := by
  obtain ⟨effect,touch,memory,_⟩ := local_memory_effect i s s.mem data form live seen (fun _ _ => rfl)
  refine ⟨h.fit,?_,h.executable⟩
  intro j hj
  have keep : ¬effect.touches (base + BitVec.ofNat 64 j) := by
    intro hit
    obtain ⟨a,present,writes,inside⟩ := touch _ hit
    have good := (allowed.2 a present _ inside).2
    exact sep _ (h.executable j hj).2 (by simpa [writes] using good)
  rw [memory,effect.frame _ _ keep]
  exact h.loaded j hj

theorem Steps.replay (h : Steps l base xs s)
    (image : Installed l A.executable base s) (sep : ∀ p, A.executable p → ¬A.writable p)
    (data : DataGrants A xs s) :
    (∃ events, Replay A s xs events (execute xs s)) ∧ Installed l A.executable base (execute xs s) := by
  induction xs generalizing s with
  | nil => exact ⟨⟨[],.nil s⟩,image⟩
  | cons i tail ih =>
    rw [Steps] at h
    obtain ⟨⟨j,pc,hit⟩,form,live,more⟩ := h
    obtain ⟨⟨events,observed,grants⟩,remaining⟩ := data
    have fetch := image.instruction pc hit
    have allowed : PermittedAccesses A s i events := by
      refine ⟨?_,grants⟩
      rintro _ ⟨k,hk,rfl⟩
      exact fetch.1 k hk
    obtain ⟨⟨_,run⟩,out⟩ := ih more (image.after sep live form observed allowed) remaining
    exact ⟨⟨_,.next live fetch (.inl form) observed allowed run⟩,out⟩

end Discv5.Step.X86_64
