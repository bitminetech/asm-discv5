import ImportedProofs.Discv5ReseedRISCV64.ObservedLocal
import ImportedProofs.Discv5ReseedRISCV64.Finish
import ImportedProofs.Discv5ReseedRISCV64.PeerBranch

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LoadBE.RISCV64 (Site)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

theorem LocalPath.append {which : LinkedImage} {base : Addr} {a b c : CPU} {left right : List Site}
    (first : LocalPath which base a left b) (last : LocalPath which base b right c) :
    LocalPath which base a (left ++ right) c := by
  induction first with
  | nil => exact last
  | cons step _ ih => exact .cons step (ih last)

theorem prefixSites_path {which : LinkedImage} {base : Addr} {s : CPU}
    (geometry : WrapperGeometry which base s) :
    LocalPath which base s prefixSites (prefixState s) ∧ (prefixState s).pc = base + 76#64 := by
  have access := LocalAccesses.of_trace fragment_offsets.1 geometry.image geometry.executable
    (prefix_permissions geometry.frame)
  exact access.linear fragment_offsets.1 (fragment_members which).1 geometry.fit geometry.aligned
    (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using geometry.pc)

theorem resumeSites_path {which : LinkedImage} {base : Addr} {s initial : CPU}
    (geometry : WrapperGeometry which base initial) (loaded : WrapperLoaded which base s.mem)
    (perms : SamePermission initial s) (pc : s.pc = base + 80#64) :
    LocalPath which base s resumeSites (resumeState s) ∧ (resumeState s).pc = base + 86#64 := by
  have order := fragment_offsets.2.1
  have empty : ∀ a ∈ dataTrace (resumeSites.filterMap projectedInstruction) s,
      a.permitted s.mem = true := by
    rw [resume_is_shaArgs, (arguments_trace s).2]
    exact fun _ h => (List.not_mem_nil h).elim
  have access := LocalAccesses.of_trace order loaded ((sameExec perms _ _).trans geometry.executable) empty
  obtain ⟨path,endPC⟩ := access.linear order (fragment_members which).2.1 geometry.fit geometry.aligned pc
  rw [resume_is_shaArgs] at path endPC
  exact ⟨path,endPC⟩

theorem restoreSites_path {which : LinkedImage} {base : Addr} {s : CPU}
    (alignedStack : (s.reg 2).toNat % 16 = 0)
    (readSlots : ∀ a ∈ saveLocations, s.mem.canRead (s.reg 2 + BitVec.ofNat 64 a.2) 8 = true)
    (loaded : WrapperLoaded which base s.mem) (executable : s.mem.canExec base (image which).length = true)
    (fit : base.toNat + (image which).length ≤ 2^64) (aligned : base.toNat % 4 = 0)
    (pc : s.pc = base + 90#64) :
    LocalPath which base s restoreSites (run restoreOps s) := by
  have order := fragment_offsets.2.2
  have access := LocalAccesses.of_trace order loaded executable (restore_prefix_permissions alignedStack readSlots)
  have member := (fragment_members which).2.2
  obtain ⟨path,endpoint⟩ := access.linear order
    (fun site seen => member site (List.mem_of_mem_take seen)) fit aligned pc
  let restored := run ((restoreSites.take 14).filterMap projectedInstruction) s
  let tail := restoreSites[14]'(by decide +kernel)
  obtain ⟨lastMember,offset,projection,valid⟩ := restores_return_complete which
  have lastSite : restored.pc = base + BitVec.ofNat 64 tail.offset := by
    rw [show tail.offset = 118 from offset]
    exact endpoint
  have sameMemory : restored.mem = s.mem := restore_prefix_memory s
  have live : WrapperLoaded which base restored.mem := sameMemory.symm ▸ loaded
  have exec : restored.mem.canExec base (image which).length = true := sameMemory.symm ▸ executable
  have rest : LocalPath which base restored [tail] (run restoreOps s) := by
    obtain ⟨half,grant⟩ := localFetchPermissions lastMember lastSite fit aligned live exec
    have code : restoreOps = (restoreSites.take 14).filterMap projectedInstruction ++
        [⟨.ret, tail.encoding.width⟩] := by decide +kernel
    rw [code,run_append]
    exact .cons ⟨lastMember,lastSite,live,projection,grant,half,valid,
      fun _ absent => (List.not_mem_nil absent).elim⟩ (.nil _)
  exact show LocalPath which base s ((restoreSites.take 14) ++ [tail]) (run restoreOps s) from path.append rest

end Discv5.Reseed.RISCV64
