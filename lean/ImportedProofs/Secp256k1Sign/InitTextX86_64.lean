import ImportedProofs.Secp256k1Sign.InitFetchX86_64
import ImportedProofs.Secp256k1Sign.InitReportX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordBuild.Change (window)
open Discv5.Baseline (Address)

set_option maxRecDepth 49000
set_option maxHeartbeats 4400000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel} {s t u v last : Cpu}
    {a : Config} {d : Fn} {z : StageStates} {tr : StageTrace}

def size (p : LeafPlan f) := (bytes p.link).length

def Text (p : LeafPlan f) (s : Cpu) : Prop :=
  ∀ i < size p, window s.mem.read f.base i = (bytes p.link)[i]!.toBitVec

theorem Text.same (h : Text p s) (eq : t.mem = s.mem) : Text p t := by
  unfold Text
  rw [eq]
  exact h

theorem Text.kept (h : Text p s)
    (keep : ∀ i < size p, window t.mem.read f.base i = window s.mem.read f.base i) :
    Text p t := fun i hi => (keep i hi).trans (h i hi)

def Loaded (p : LeafPlan f) (j : Journey) : List Block → Prop
  | [] => True
  | b :: bs => Text p (j b) ∧ Loaded p j bs

theorem Loaded.get {j : Journey} {bs : List Block} (h : Loaded p j bs)
    {b : Block} (mem : b ∈ bs) : Text p (j b) := by
  induction bs with
  | nil => contradiction
  | cons c bs ih =>
    rw [Loaded] at h
    rcases List.mem_cons.mp mem with rfl | m
    · exact h.1
    · exact ih h.2 m

theorem Loaded.append {j : Journey} {xs ys : List Block}
    (left : Loaded p j xs) (right : Loaded p j ys) :
    Loaded p j (xs ++ ys) := by
  induction xs with
  | nil => exact right
  | cons x xs ih =>
    rw [Loaded] at left
    exact ⟨left.1,ih left.2⟩

theorem Loaded.changeView {j k : Journey} {xs : List Block}
    (h : Loaded p j xs) (eq : ∀ b ∈ xs, k b = j b) : Loaded p k xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [Loaded] at h ⊢
    rw [eq x List.mem_cons_self]
    exact ⟨h.1,ih h.2 (fun b m => eq b (List.mem_cons_of_mem _ m))⟩

structure OpenText (p : LeafPlan f) (s : Cpu) : Prop where
  initial : Text p s
  stack : ∀ i < size p, Outside s (f.base + BitVec.ofNat 64 i)
  key : OutsideKey p f.base (size p)

theorem Started.loaded {xs} (h : Started p s u v a xs) (access : OpenText p s) :
    Loaded p (openingAt s u v) opening ∧ Text p v := by
  have start : Text p (startCPU s) :=
    access.initial.kept fun i hi => h.launch.outside _ (access.stack i hi)
  obtain ⟨r,run⟩ := h.stage
  have site : Text p (atKey u) := start.kept (h.launch.stage.outside run access.key.stage)
  have zero : Text p u := site.same (At.key_call (run.resume h.launch.stage.sitePC)).2.1.symm
  have key : Text p v := start.kept (h.kept access.key)
  exact ⟨⟨access.initial,start,zero,site,key,trivial⟩,key⟩

theorem Refused.loaded {xs} (h : Refused p s a u v xs) (access : OpenText p s) :
    Loaded p (openingAt s u v) (path (route a)) := by
  obtain ⟨bad,start,_⟩ := h
  rw [route_rejected bad,path]
  obtain ⟨beginning,key⟩ := start.loaded access
  have mem : (rejectState v).mem = v.mem :=
    (key_invalid start.result.pos start.result.result bad p.rejectPC p.leavePC).2
  have err : v.regs.rax = 4 := by
    have status := start.result.result
    rw [KeyCall.Outcome,bad] at status
    exact status
  have before := (key_check v f.base start.result.pos.live start.result.pos.pc
    (by rw [err];decide) p.rejectPC).2.2.2.1
  exact beginning.append ⟨key.same before,key.same mem,trivial⟩

end Discv5.Init.X86_64
