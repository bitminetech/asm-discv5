import Proofs.Discv5ShellReceiveMacOSArm64MarkStage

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

theorem BitmapArea.word {a : Address} (heap : BitmapArea watch c p x y)
    (loader : Binding.LoaderByte (c.base-Linked.base) c.sp a ∨ watch a) {fd : BitVec 32}
    (ptr : s.readReg64 (.gpr 11) = p) (idx : s.readReg32 (.gpr 10) = fd >>> 5)
    (fit : 4*(fd.toNat/32)+4 ≤ bitmapBytes x y) :
    Apart a (evalAddrMode s setMode).1 4 := by
  rw [set_address ptr idx]
  exact (heap.data _ loader).subspan _ 4 fit

theorem store_socket_stage (h : Active c s) (pc : s.pc = sitePC c.base 111)
    (space : SetSpace c s.mem p x y) (ptr : s.readReg64 (.gpr 11) = p)
    (read : s.mem.canRead (c.sp+200) 4 = true) (socket : s.mem.read32 (c.sp+200) = x)
    (current : LoadedAt c s l) (area : LoadArea watch c) (heap : BitmapArea watch c p x y) :
    ∃ tr t, tr.length = 5 ∧ Segment c.base c.stop s tr t ∧ t.pc = sitePC c.base 116 ∧
      SetStep c s t p x y ∧ t.mem = putSet s.mem p (x.toNat/32) (maskWord x.toNat) ∧
      Stage watch c s t l l 5 [] := by
  obtain ⟨tr,v,n,path,live,site,f,idx,mask,lead⟩ :=
    bitmap_mask_stage socket_mask h pc read current area ⟨200,rfl,by decide⟩
  rw [socket] at idx mask
  have a := space.keep (f.step live (p := p) (x := x) (y := y)).delta
  have last := live.step site (.str .W32 (.gpr 12) setMode) (by decide) (by decide +kernel)
  rw [set_store _ _ (f.pointer.trans ptr) idx (a.word_write (x_fit x y)),mask] at last
  have store := set_step live a _ (x_fit x y) (maskWord x.toNat)
  have done := Stage.segment last lead.loaded
    (lead.loaded.bitmap heap (bitmap_change c store.delta)) area (by
      intro addr m o j
      obtain rfl := List.mem_singleton.mp j
      exact DataApart.store (heap.word m (f.pointer.trans ptr) idx (x_fit x y)))
  refine ⟨_,_,by simp [n],path.append last,advance site,(f.step live).trans store,?_,lead.append done⟩
  change putSet v.mem _ _ _ = _
  rw [f.frame.memory]


theorem store_queue_stage (h : Active c s) (pc : s.pc = sitePC c.base 116)
    (space : SetSpace c s.mem p x y) (ptr : s.readReg64 (.gpr 11) = p)
    (read : s.mem.canRead (c.sp+208) 4 = true) (queue : s.mem.read32 (c.sp+208) = y)
    (current : LoadedAt c s l) (area : LoadArea watch c) (heap : BitmapArea watch c p x y) :
    ∃ tr t, tr.length = 7 ∧ Segment c.base c.stop s tr t ∧ t.pc = sitePC c.base 123 ∧
      SetStep c s t p x y ∧ t.mem = insertQueue s.mem p y.toNat ∧
      Stage watch c s t l l 7 [] := by
  obtain ⟨tr,v,n,path,live,site,f,idx,mask,lead⟩ :=
    bitmap_mask_stage queue_mask h pc read current area ⟨208,rfl,by decide⟩
  rw [queue] at idx mask
  have a := space.keep (f.step live (p := p) (x := x) (y := y)).delta
  have load := live.step site (.ldr .W32 .W32 false (.gpr 13) setMode) (by decide) (by decide +kernel)
  rw [set_load _ _ (f.pointer.trans ptr) idx (a.word_read (y_fit x y))] at load
  let word := readSet v.mem p (y.toNat/32)
  let w := put32 v 13 word
  have hw : Active c w := live.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ live.live
  have nw : w.pc = sitePC c.base 121 := advance site
  have combine := hw.step nw combineSet (by decide) (by decide +kernel)
  have bits : w.readReg32 (.gpr 12) = maskWord y.toNat := mask
  rw [combine_word,placed_low v 13 word (by decide),bits] at combine
  let value := word ||| maskWord y.toNat
  let d := put32 w 13 value
  have g : StableSet v d := ⟨⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩,rfl,rfl,rfl,rfl⟩
  have hd := live.keep g.frame live.live
  have nd : d.pc = sitePC c.base 122 := advance nw
  have last := hd.step nd (.str .W32 (.gpr 13) setMode) (by decide) (by decide +kernel)
  have pointer : d.readReg64 (.gpr 11) = p := f.pointer.trans ptr
  have index : d.readReg32 (.gpr 10) = y >>> 5 := idx
  rw [set_store _ _ pointer index (a.word_write (y_fit x y)),placed_low w 13 value (by decide)] at last
  have store := set_step hd (show SetSpace c d.mem p x y from a) _ (y_fit x y) value
  have rest := ((load.append combine).append last)
  have done := Stage.segment rest lead.loaded
    (lead.loaded.bitmap heap (bitmap_change c store.delta)) area (by
      intro addr m o j
      simp only [List.mem_append,List.mem_singleton] at j
      rcases j with (rfl|rfl)|rfl
      · exact DataApart.load (heap.word m (f.pointer.trans ptr) idx (y_fit x y))
      · exact DataApart.quiet
      · exact DataApart.store (heap.word m pointer index (y_fit x y)))
  refine ⟨_,_,by simp [n],((path.append load).append combine).append last,advance nd,
    ((f.step live).trans (g.step hd)).trans store,?_,lead.append done⟩
  change insertQueue v.mem p y.toNat = _
  rw [f.frame.memory]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
