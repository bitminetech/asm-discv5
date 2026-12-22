import ImportedProofs.Secp256k1Sign.DatagramFetchX86_64
import Proofs.Poly1305.X86Fragments

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (operationChecked operation_checked execute_live_before
  DataGrants LocalForm localAccesses local_memory_effect)
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 44000
set_option maxHeartbeats 5200000

def Fetched (exec : Word → Prop) (s : Cpu) (i : Instr) :=
  (∀ k < i.len, let a := s.rip + BitVec.ofNat 64 k
    canonical a = true ∧ exec a) ∧
  decodeChunk (readInstruction s.mem s.rip i.len) = some i

variable {l : LinkLayout} {base : Word} {s t u : Cpu} {A : Authority}
  {xs ys : List Instr} {tr tr' : List Crypto.X86_64.Event}

theorem Installed.instruction {exec : Word → Prop} (h : Installed l exec base s)
    {i : Instr} {n : Nat} (pc : s.rip = base + BitVec.ofNat 64 n)
    {b : Block} (hit : (n,i) ∈ located l b) : Fetched exec s i := by
  rw [Fetched,pc]
  exact h.fetch b hit

inductive Replay (A : Authority) : Cpu → List Instr → List Crypto.X86_64.Event → Cpu → Prop where
  | nil (s : Cpu) : Replay A s [] [] s
  | next {s t : Cpu} {i : Instr} {xs : List Instr} {tr : List Crypto.X86_64.Event} {data : List DataAccess}
      (live : s.ms = none) (fetch : Fetched A.executable s i) (form : LocalForm i)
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

def straight : List Instr → Bool
  | [] => true
  | i :: tail => operationChecked i.op && (tail.isEmpty || Crypto.X86_64.linear i) && straight tail

theorem block_checked (l : LinkLayout) (b : Block) (localBlock : b.edge = none) :
    straight (block l b) = true := by
  have all : order.all (fun k => k.edge.isSome || straight (block l k)) = true := by
    cases l <;> decide +kernel
  simpa only [localBlock,Option.isSome_none,Bool.false_or] using
    List.all_eq_true.mp all b (all_blocks b)

theorem replay_at {b : Block} {n : Nat}
    (code : Installed l A.executable base s) (sep : ∀ p, A.executable p → ¬A.writable p)
    (matchCode : ∀ p ∈ atOffsets n xs, p ∈ located l b)
    (ok : straight xs = true) (pc : s.rip = base + BitVec.ofNat 64 n)
    (data : DataGrants A xs s) (live : (execute xs s).ms = none) :
    (∃ events, Replay A s xs events (execute xs s)) ∧ Installed l A.executable base (execute xs s) := by
  induction xs generalizing n s with
  | nil => exact ⟨⟨[],.nil s⟩,code⟩
  | cons i tail ih =>
    rw [straight,Bool.and_eq_true,Bool.and_eq_true] at ok
    rw [atOffsets] at matchCode
    have form : LocalForm i := operation_checked ok.1.1
    have before := execute_live_before _ _ live
    obtain ⟨⟨events,observed,grants⟩,remaining⟩ := data
    have fetch := code.instruction pc (matchCode (n,i) (by simp))
    have allowed : PermittedAccesses A s i events := by
      refine ⟨?_,grants⟩
      rintro _ ⟨k,hk,rfl⟩
      exact fetch.1 k hk
    have image := code.after sep before form observed allowed
    cases tail with
    | nil => exact ⟨⟨_,.next before fetch form observed allowed (.nil _)⟩,image⟩
    | cons j tail =>
      have after := execute_live_before (j :: tail) (step i s) live
      have next := form.next_pc before after (by simpa using ok.1.2)
      rw [pc,BitVec.add_assoc,← BitVec.ofNat_add] at next
      obtain ⟨⟨_,run⟩,out⟩ := ih image (fun p h => matchCode p (List.mem_cons_of_mem _ h))
        ok.2 next remaining live
      exact ⟨⟨_,.next before fetch form observed allowed run⟩,out⟩

theorem block_run (b : Block) (localBlock : b.edge = none)
    (code : Installed l A.executable base s) (sep : ∀ p, A.executable p → ¬A.writable p)
    (pc : s.rip = base + BitVec.ofNat 64 (offset b))
    (data : DataGrants A (block l b) s) (live : (execute (block l b) s).ms = none) :
    (∃ events, Replay A s (block l b) events (execute (block l b) s)) ∧
      Installed l A.executable base (execute (block l b) s) :=
  replay_at (b := b) code sep (fun _ h => h) (block_checked l b localBlock) pc data live

theorem call_run (e : Edge) (code : Installed l A.executable base s)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (site e))
    (target : canonical (base + BitVec.ofInt 64 (targetOffset l e)) = true) :
    Fetched A.executable s (branch l e) ∧ step (branch l e) s = enter l e base s :=
  ⟨code.instruction (b := .call e) pc (by simp [located,offset,block,atOffsets]),
    call_effect l e base s live pc target⟩

end Discv5.OnDatagram.X86_64
