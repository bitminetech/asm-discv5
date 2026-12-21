import ImportedProofs.Secp256k1Sign.InitCoverageX86_64

namespace Discv5.Init.X86_64

open X86
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64 (Covered covered_add covered_self parent_append popTrace popped_view)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.Poly1305.X86_64 (enteredCaller entered_caller_state caller_enter_execution)
set_option maxRecDepth 46000
set_option maxHeartbeats 6800000

open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots popInstruction release_step pop_step)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction call_push_step)
open Crypto.Poly1305.X86_64 (callerEnter move)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)


open Crypto.HMACSHA256.X86_64 (saveRegister restoreSlot releaseFrame)

open Crypto.Baseline (BorrowScope AccessEvent)
variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t : Cpu} {a : Config} {l : LinkLayout} {scope : BorrowScope}

open Discv5.RecordBuild.X86_64
open Discv5.RecordChange.X86_64 (Protected protect)

structure FrameRights (scope : BorrowScope) (f : Frame) : Prop where
  text : covers scope.protected f.base extent
  stack : covers scope.exclusive f.sp 2216
  pushed : covers scope.exclusive (f.sp - 8) 8
  link : covers scope.protected (f.sp + 2216) 8
  config : covers scope.protected f.config 152

theorem FrameRights.byte {d : DataAccess} (h : FrameRights scope f) (ok : inRange f d)
    (j : Nat) (small : j < d.bytes) :
    scope.protected (d.address + BitVec.ofNat 64 j) ∧
    (d.write = true → scope.exclusive (d.address + BitVec.ofNat 64 j)) := by
  rcases ok with frame | seq | ⟨read,link | ctx⟩
  · obtain ⟨k,fit,eq⟩ := frame.byte j small
    rw [eq]
    exact ⟨.inr (h.stack k fit),fun _ => h.stack k fit⟩
  · obtain ⟨k,fit,eq⟩ := seq.byte j small
    rw [eq]
    exact ⟨.inr (h.pushed k fit),fun _ => h.pushed k fit⟩
  · obtain ⟨k,fit,eq⟩ := link.byte j small
    rw [eq]
    exact ⟨h.link k fit,fun write => by simp [read] at write⟩
  · obtain ⟨k,fit,eq⟩ := ctx.byte j small
    rw [eq]
    exact ⟨h.config k fit,fun write => by simp [read] at write⟩

theorem FrameRights.allowed {trace : List Event} (h : FrameRights scope f)
    (inside : contained f trace) : Allowed scope (trace.map reported) := by
  apply EventsSafe.allowed
  intro e hit
  obtain ⟨pc,data⟩ := inside e hit
  refine ⟨?_,?_,fun _ no => no,fun _ no => no⟩
  · rintro _ (⟨j,fit,rfl⟩ | ⟨d,mem,_,j,fit,rfl⟩)
    · obtain ⟨k,small,eq⟩ := pc.byte j fit
      exact eq.symm ▸ h.text k small
    · exact (h.byte (data d mem) j fit).1
  · rintro _ ⟨d,mem,write,j,fit,rfl⟩
    exact (h.byte (data d mem) j fit).2 write

def localEvents (l : LinkLayout) (j : Journey) (a : Config) :=
  (path (route a)).flatMap fun b => (observedBlock l j b).map reported

theorem Recorded.protected {j tr} (h : Recorded g label s a j tr)
    (access : Resources g label s a) (rights : FrameRights scope f) :
    Protected scope (localEvents p.link j a) := by
  apply protect
  intro e hit
  obtain ⟨b,mem,event⟩ := List.mem_flatMap.mp hit
  exact rights.allowed (h.located access mem).covered e event

end Discv5.Init.X86_64
