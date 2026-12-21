import ImportedProofs.Secp256k1Sign.InitSpanARM64

namespace Discv5.Init.ARM64

open Discv5.RecordBuild.Change (covers)
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64
open Discv5.RecordChange.ARM64 (linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope AccessEvent EnvironmentAccess DataRace)

set_option maxRecDepth 49000
set_option maxHeartbeats 3700000

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t : State} {a : Config} {l : LinkLayout} {scope : BorrowScope}
    {back key rc : Address}

open Discv5.RecordChange.ARM64 (Protected protect)

structure FrameRights (scope : BorrowScope) (f : Frame) : Prop where
  text : covers scope.protected f.base extent
  stack : covers scope.exclusive f.sp 2256
  config : covers scope.protected f.config 152

theorem FrameRights.byte {d : DataAccess} (h : FrameRights scope f) (ok : inRange f d)
    (j : Nat) (small : j < d.bytes) :
    scope.protected (d.address + BitVec.ofNat 64 j) ∧
    (d.write = true → scope.exclusive (d.address + BitVec.ofNat 64 j)) := by
  rcases ok with frame | ⟨read,cfg⟩
  · obtain ⟨k,fit,eq⟩ := frame.byte j small
    rw [eq]
    exact ⟨.inr (h.stack k fit),fun _ => h.stack k fit⟩
  · obtain ⟨k,fit,eq⟩ := cfg.byte j small
    rw [eq]
    exact ⟨h.config k fit,fun write => by simp [read] at write⟩

theorem FrameRights.allowed {trace : List InstructionObservation} (h : FrameRights scope f)
    (inside : contained f trace) : Allowed scope (trace.map observedAccessEvent) := by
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
  (path (route a)).flatMap fun b => (observedBlock l j b).map observedAccessEvent

theorem Recorded.protected {j tr} (h : Recorded g label s a j tr)
    (access : Resources g label s a) (rights : FrameRights scope f) :
    Protected scope (localEvents p.link j a) := by
  apply protect
  intro e hit
  obtain ⟨b,mem,event⟩ := List.mem_flatMap.mp hit
  have bound : contained f (observedBlock p.link j b) := by
    rw [observedBlock,(h.located access mem).local_events]
    exact event_range b
  exact rights.allowed bound e event

end Discv5.Init.ARM64
