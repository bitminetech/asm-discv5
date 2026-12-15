import Proofs.Discv5ShellReceiveMacOSArm64SelectArgsStage

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Zero.ARM64 (fill)
variable {p : Address} {x y : BitVec 32} {old : CancelState} {q : Queue}

def Loader.prepared (l : Loader) (c : Context) :=
  (l.allocating c).advance c Service.enableSelect.image

def prepareChecks (c : Context) (old : CancelState) (abi : SelectABI)
    (p : Address) (x y : BitVec 32) :=
  setAllocationChecks c old abi.choice p x y ++ [selectEnableCheck c old abi.enable]

theorem to_select_stage (a : Area c) (point : WritePoint c s 97)
    (space : SetSpace c s.mem p x y) (socket : socketFD c s = x) (queue : queueFD c s = y)
    (first : s.mem.canRead (c.sp+200) 4 = true) (release : ReleaseSpace c s.mem old q)
    (abi : SelectABI) (current : LoadedAt c s l) (area : LoadArea watch c) (heap : BitmapArea watch c p x y) :
    ∃ trace t, ToSelect c s old abi p trace t ∧ trace.length = 43 ∧ AtSelect c s t p x y ∧
      Stage watch c s t l (l.prepared c) 67 (prepareChecks c old abi p x y) := by
  obtain ⟨front,v,init,n,prepared,lead⟩ :=
    set_run_stage a point space socket queue first release.close.queue old abi.choice current area heap
  have mode : SavedMode c v old := ⟨prepared.delta.readable _ _ release.readable,
    (set_frame32 a space prepared.delta 224 (by decide)).trans release.mode⟩
  obtain ⟨mid,w,run,k,live,pc,f,ready,err,high,middle⟩ :=
    select_enable_stage prepared.live mode prepared.site abi.enable lead.loaded area
  obtain ⟨tail,t,j,path,active,site,g,args,flags,code,last⟩ :=
    select_args_stage (p := p) live pc (high.trans prepared.high)
    (by rw [f.memory];exact prepared.delta.readable _ _ release.close.bitmap)
    (by rw [f.memory];exact prepared.pointer) middle.loaded area
  refine ⟨_,t,⟨front,v,mid,w,tail,rfl,init,run,path⟩,by simp [n,k,j],⟨active,site,
    (prepared.kept.trans f.args).trans g.args,flags.trans (ready.trans prepared.ready),
    code.trans (err.trans prepared.err),?_,?_,?_,args⟩,(lead.append middle).append last⟩
  · rw [g.memory,f.memory]; exact prepared.pointer
  · rw [g.memory,f.memory]; exact prepared.image
  · rw [g.memory,f.memory]; exact prepared.delta

end Timer

end Discv5.ShellReceive.MacOS.ARM64
