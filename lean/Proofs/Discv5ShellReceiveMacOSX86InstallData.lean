import Proofs.Discv5ShellReceiveMacOSX86ThreadStage

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

def DataApart (a : Val) (o : Access) := ReadOutside a o ∧ WriteOutside a o

theorem DataApart.quiet {a pc : Val} {len : Nat} : DataApart a ⟨pc,len,none,none⟩ := by
  simp [DataApart,ReadOutside,WriteOutside]

theorem DataApart.store {a pc p : Val} {n len : Nat} (away : ApartBytes p a n) :
    DataApart a ⟨pc,len,none,some (p,n)⟩ := by
  refine ⟨by simp [ReadOutside],?_⟩
  intro _ _ eq; cases eq; exact away

theorem DataApart.load {a pc p : Val} {n len : Nat} (away : ApartBytes p a n) :
    DataApart a ⟨pc,len,some (p,n),none⟩ := by
  refine ⟨?_,by simp [WriteOutside]⟩
  intro _ _ eq; cases eq; exact away

theorem part_frame {a p : Val} {n : Nat} (frame : ApartBytes p a n)
    (off width : Nat) (fit : off+width ≤ n) : ApartBytes (p+BitVec.ofNat 64 off) a width := by
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact frame _ (by omega)

theorem install_data {a : Val} (live : u.ms = none) (frame : ApartBytes u.regs.rsp a 216)
    (thread : WordApart (u.regs.rax+8) a) (i : Fin installCleanup.length) :
    DataApart a (observe (prefixState u installCleanup i.val) installCleanup[i.val]) := by
  have full (x : Val) : Value.trunc .q x = x := BitVec.and_allOnes
  rcases i with ⟨n,fit⟩
  change n < 10 at fit
  have slots : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases slots with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [prefixState,installCleanup,List.take_succ_cons,List.take_zero,List.foldl_cons,
      List.foldl_nil,stack_register,live,callback_address,stack_immediate,head_load,stack_address,
      Regs.get,Regs.set,full]
    simp [observe,atStack,threadHead,Ea.addr,Ea.offset,Regs.get,Size.bytes]
  · exact DataApart.store (part_frame frame 200 8 (by decide))
  · exact DataApart.quiet
  · exact DataApart.store (part_frame frame 176 8 (by decide))
  · exact DataApart.store (part_frame frame 208 8 (by decide))
  · exact DataApart.quiet
  · exact DataApart.store (part_frame frame 184 8 (by decide))
  · exact DataApart.load thread
  · exact DataApart.store (part_frame frame 192 8 (by decide))
  · exact DataApart.quiet
  · exact DataApart.store thread

end Timer

end Discv5.ShellReceive.MacOS.X86_64
