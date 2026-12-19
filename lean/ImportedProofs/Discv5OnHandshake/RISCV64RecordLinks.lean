import ImportedProofs.Discv5OnHandshake.RISCV64RecordStages

namespace Discv5.Hash.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.ENRDecode.RISCV64 (Retired Quiet Covered retired_move)
open Discv5.IDVerify.RISCV64 (hashSetupSteps)

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

variable {linked : LinkedImage} {layout : TranslatedMemory} {ram : Addr → Prop}
  {s t : CPU} {m mid out : RegisterMachine} {base stop : Addr}
  {peers : List (Option (PeerWrite layout ram))} {es : List Access}
  {p : Discv5.Copy.RISCV64.Placement}

theorem prefix_call_pc (entry : NativeEntry layout ram p linked s m)
    (len : peers.length = (prefixBlock linked).length)
    (path : ScheduledLocal layout ram linked (wrappedAddress linked) m peers (prefixBlock linked) es mid) :
    mid.regs.get? .PC = some (callPC linked .copy) := by
  obtain ⟨logical,near⟩ := prefix_logical entry.geometry entry.code entry.executable entry.pc
  obtain ⟨other,run,state,_⟩ := logical.scheduled entry.platform entry.view
    (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) peers len
  cases path.deterministic run
  exact state.regs.pc.trans (congrArg some near)

theorem digest_call_pc {initial : RegisterMachine} {copied : CPU} {peer}
    (platform : PeerPlatform layout ram initial s)
    (mapped : VirtualState layout m copied)
    (sys : SystemRegistersAgree initial m) (frame : RAMFrame ram initial m)
    (perms : SamePermission s copied)
    (code : WrapperLoaded linked (wrappedAddress linked) copied.mem)
    (executable : s.mem.canExec (wrappedAddress linked) 104 = true)
    (resume : copied.pc = resumePC linked .copy)
    (selected : copied.reg 18 = s.reg 13)
    (len : peers.length = (digestArgsBlock linked).length)
    (args : ScheduledLocal layout ram linked (wrappedAddress linked) m peers (digestArgsBlock linked)
      (argsObservation linked) mid)
    (select : ScheduledLocal layout ram linked (wrappedAddress linked) mid [peer] [selectorSite linked]
      (selectorObservation linked) out) :
    out.regs.get? .PC = some (callPC linked (digestKind (s.reg 13))) := by
  obtain ⟨argPath,argPC⟩ := digest_args_logical code (retained_exec perms _ _ executable) resume
  obtain ⟨argCode,argExec,argPerms⟩ := argPath.keeps_memory_authority code (retained_exec perms _ _ executable)
  have current : SamePermission s (digestArgs copied) := fun a => (perms a).trans (argPerms a)
  obtain ⟨_,run,view,stable,keep⟩ := argPath.scheduled platform mapped sys perms frame peers len
  cases args.deterministic run
  obtain ⟨next,pc,_,_⟩ := selector_correct argCode argExec argPC
  have selector : (digestArgs copied).reg 18 = s.reg 13 := (digest_arg_effects copied).2.1.trans selected
  rw [selector] at pc
  obtain ⟨_,jump,state,_⟩ := next.scheduled platform view (sys.trans stable) current
    (frame.trans keep) [peer] rfl
  cases select.deterministic jump
  exact state.regs.pc.trans (congrArg some pc)

theorem ScheduledLocal.retired {code} (path : ScheduledLocal layout ram linked base m peers code es out)
    (idle : Quiet peers) (safe : Covered (· ≠ stop) es) : Retired stop m peers.length out := by
  induction path with
  | nil => exact .nil
  | cons view _ _ _ step _ _ _ ih =>
    obtain ⟨rfl,quiet⟩ := idle.tail
    refine .cons ?_ step (ih quiet safe.split.2)
    exact fun bad => safe.split.1.split.1.pc (Option.some.inj (view.regs.pc.symm.trans bad))

theorem link_retired {peer : Option (PeerWrite layout ram)} {ast} {kind : Target}
    (run : PeerLocalPath layout ram m [peer] [ast] out) (idle : peer = none)
    (pc : m.regs.get? .PC = some (callPC linked kind))
    (safe : Covered (· ≠ stop) (linkObservation linked kind)) : Retired stop m 1 out := by
  subst peer
  cases run with
  | cons step _ rest =>
    cases rest
    exact .cons (fun bad => Covered.pc safe (Option.some.inj (pc.symm.trans bad))) step .nil

end Discv5.Hash.RISCV64
