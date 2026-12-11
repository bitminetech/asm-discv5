import ImportedProofs.Discv5MessageDecrypt.X86_64.Call
import ImportedProofs.Discv5MessageDecrypt.X86_64.Setup
import ImportedProofs.Discv5MessageDecrypt.X86_64.Guard

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.AES128CTR.X86_64 (CtrLocalForm)

local notation "GcmImage" => Crypto.AES128GCMAD.X86_64.Image
local notation "GCM" => Crypto.AES128GCMAD.X86_64.family

def wrapperFamily (base : Val) (copy gcm : UInt32) : Family Unit where
  bytes := fun _ => chunks copy gcm
  address := fun _ => base
  decoder := fun _ chunk => decode chunk 0
  form := (GCM base).form .wrapper |> fun f _ => f
  observes := (GCM base).observes .wrapper |> fun f _ => f
  observes_overlay _ := (GCM base).observes_overlay .wrapper
  memory_effect form := (GCM base).memory_effect (r := .wrapper) form
  platform form := (GCM base).platform (r := .wrapper) form

def family (base child : Val) (copy gcm : UInt32) : Family (Sum Unit GcmImage) where
  bytes := Sum.elim (wrapperFamily base copy gcm).bytes (GCM child).bytes
  address := Sum.elim (wrapperFamily base copy gcm).address (GCM child).address
  decoder := Sum.elim (wrapperFamily base copy gcm).decoder (GCM child).decoder
  form := Sum.elim (wrapperFamily base copy gcm).form (GCM child).form
  observes := Sum.elim (wrapperFamily base copy gcm).observes (GCM child).observes
  observes_overlay selected := by
    cases selected
    · exact (wrapperFamily base copy gcm).observes_overlay _
    · exact (GCM child).observes_overlay _
  memory_effect {r} := by
    cases r
    · exact (wrapperFamily base copy gcm).memory_effect
    · exact (GCM child).memory_effect
  platform {r} := by
    cases r
    · exact (wrapperFamily base copy gcm).platform
    · exact (GCM child).platform

theorem lift_wrapper {base child : Val} {copy gcm : UInt32} {authority : Authority}
    {s out : Cpu} {events : List Event}
    (path : LinkedReplay (wrapperFamily base copy gcm) authority s events out) :
    LinkedReplay (family base child copy gcm) authority s events out := by
  induction path with
  | nil => exact .nil _
  | @step state result routine inst events data live fetched form seen rights _ ready =>
    exact @LinkedReplay.step (Sum Unit GcmImage) (family base child copy gcm) authority
      state result (.inl routine) inst events data live fetched form seen rights ready

theorem lift_open {base child : Val} {copy gcm : UInt32} {authority : Authority}
    {s out : Cpu} {events : List Event}
    (path : LinkedReplay (GCM child) authority s events out) :
    LinkedReplay (family base child copy gcm) authority s events out := by
  induction path with
  | nil => exact .nil _
  | @step state result routine inst events data live fetched form seen rights _ ready =>
    exact @LinkedReplay.step (Sum Unit GcmImage) (family base child copy gcm) authority
      state result (.inr routine) inst events data live fetched form seen rights ready

end Discv5.MessageDecrypt.X86_64
