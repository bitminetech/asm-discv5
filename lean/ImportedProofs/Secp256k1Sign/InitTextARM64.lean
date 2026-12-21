import ImportedProofs.Secp256k1Sign.InitPermissionsARM64
import ImportedProofs.Secp256k1Sign.InitFetchARM64
import ImportedProofs.Secp256k1Sign.InitReportARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordBuild.Change (window)
open Discv5.Baseline (Address)

set_option maxRecDepth 49000
set_option maxHeartbeats 4400000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel} {s t u v last : State}
    {a : Config} {d : Fn} {z : StageStates} {tr : StageTrace}

def size (p : LeafPlan f) := (bytes p.link).length

def Text (p : LeafPlan f) (s : State) : Prop :=
  ∀ i < size p, window s.mem.read8 f.base i = (bytes p.link)[i]!.toBitVec ∧
    (s.mem.perm (f.base + BitVec.ofNat 64 i)).x = true

theorem Text.same (h : Text p s) (eq : t.mem = s.mem) : Text p t := by
  unfold Text
  rw [eq]
  exact h

theorem Text.forward {u : State} (h : Text p s) (x : KeepsX p u t) (old : Text p u)
    (keep : ∀ i < size p, window t.mem.read8 f.base i = window s.mem.read8 f.base i) :
    Text p t := by
  intro i hi
  exact ⟨(keep i hi).trans (h i hi).1,by rw [x i hi]; exact (old i hi).2⟩

theorem Text.kept (h : Text p s) (x : KeepsX p s t)
    (keep : ∀ i < size p, window t.mem.read8 f.base i = window s.mem.read8 f.base i) :
    Text p t := h.forward x h keep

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

structure OpenText (p : LeafPlan f) (s : State) : Prop where
  initial : Text p s
  stack : ∀ i < size p, Outside s (f.base + BitVec.ofNat 64 i)
  key : OutsideKey p f.base (size p)

theorem Started.loaded {xs} (h : Started p s u v a xs) (access : OpenText p s) :
    Loaded p (openingAt s u v) opening ∧ Text p v := by
  have start : Text p (startCPU s) :=
    access.initial.kept h.launch.permissions fun i hi => h.launch.outside _ (access.stack i hi)
  obtain ⟨r,run⟩ := h.stage
  have perm := run.permissions h.launch.stage.sitePC
  have eq : (atKey u).mem = u.mem := (At.key_call (run.resume h.launch.stage.sitePC)).2.1
  have site : Text p (atKey u) :=
    start.kept (perm.trans (KeepsX.same eq)) (h.launch.stage.outside run access.key.stage)
  have zero : Text p u := site.same eq.symm
  have key : Text p v := start.forward h.permissions site (h.kept access.key)
  exact ⟨⟨access.initial,start,zero,site,key,trivial⟩,key⟩

theorem Refused.loaded {xs} (h : Refused p s a u v xs) (access : OpenText p s) :
    Loaded p (openingAt s u v) (path (route a)) := by
  obtain ⟨bad,start,_⟩ := h
  rw [route_rejected bad,path]
  obtain ⟨beginning,key⟩ := start.loaded access
  have mem : (rejectState v).mem = v.mem :=
    (key_invalid start.result.pos start.result.result bad).2
  have before := mem
  exact beginning.append ⟨key.same before,key.same mem,trivial⟩

end Discv5.Init.ARM64
