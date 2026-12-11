import ImportedProofs.Discv5MessageDecrypt.X86_64.CopyNative
import ImportedProofs.Discv5MessageDecrypt.X86_64.Return

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

structure WrapperStep (base : Val) (copy gcm : UInt32) (authority : Authority)
    (state : Cpu) (site : Nat) (instruction : Instr) (accesses : List DataAccess) : Prop where
  image : (site, instruction) ∈ linkedSites copy gcm
  pc : state.rip = base + BitVec.ofNat 64 site
  live : state.ms = none
  form : (wrapperFamily base copy gcm).form () instruction
  observed : (wrapperFamily base copy gcm).observes () state instruction = some accesses
  permitted : PermittedAccesses authority state instruction accesses

theorem WrapperStep.replay {base : Val} {copy gcm : UInt32} {authority : Authority}
    {s : Cpu} {i : Instr} {site : Nat} {accesses : List DataAccess}
    (one : WrapperStep base copy gcm authority s site i accesses)
    (present : Crypto.X86_64.FieldReplay.loaded (chunks copy gcm) base s) :
    LinkedReplay (wrapperFamily base copy gcm) authority s [(s.rip, i, accesses)] (step i s) := by
  have atOffset : site ∈ offsets := by
    rw [← linked_offsets copy gcm]
    exact List.mem_map.mpr ⟨(site, i), one.image, rfl⟩
  have fits : site < 2 ^ 64 := by simp [offsets] at atOffset; omega
  exact .step (r := ()) one.live
    (Crypto.X86_64.FieldReplay.fetch_loaded present one.pc fits (linked_decode_at one.image))
    one.form one.observed one.permitted (.nil _)

inductive WrapperPath (base : Val) (copy gcm : UInt32) (authority : Authority) :
    Cpu → List Instr → List Event → Cpu → Prop where
  | nil (s) : WrapperPath base copy gcm authority s [] [] s
  | cons {s out : Cpu} {site : Nat} {i : Instr} {rest : List Instr} {events : List Event}
      {data : List DataAccess}
      (head : WrapperStep base copy gcm authority s site i data)
      (tail : WrapperPath base copy gcm authority (step i s) rest events out) :
      WrapperPath base copy gcm authority s (i :: rest) ((s.rip, i, data) :: events) out

theorem WrapperPath.replay {base : Val} {copy gcm : UInt32} {authority : Authority}
    {s out : Cpu} {code : List Instr} {events : List Event}
    (path : WrapperPath base copy gcm authority s code events out)
    (rights : CodeAuthority (chunks copy gcm) base authority)
    (present : Crypto.X86_64.FieldReplay.loaded (chunks copy gcm) base s) :
    LinkedReplay (wrapperFamily base copy gcm) authority s events out := by
  induction path with
  | nil => exact .nil _
  | cons head _ ih =>
    have first := head.replay present
    exact first.append (ih (first.keeps_code rights present))

theorem WrapperPath.executes {base : Val} {copy gcm : UInt32} {authority : Authority}
    {s out : Cpu} {code : List Instr} {events : List Event}
    (path : WrapperPath base copy gcm authority s code events out) :
    executeLinear code s = out := by
  induction path with
  | nil => rfl
  | cons _ _ ih => exact ih

end Discv5.MessageDecrypt.X86_64
