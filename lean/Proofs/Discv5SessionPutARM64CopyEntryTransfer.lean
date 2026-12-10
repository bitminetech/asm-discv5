import Requirements.Discv5CopyARM64
import Proofs.Discv5ENREndpointARM64Memory
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem copy_entry_transfer (a b : State) (entry : Discv5.Copy.ARM64.Entry a)
    (pc : b.pc = a.pc) (sp : b.sp = a.sp)
    (dst : b.readReg64 .x0 = a.readReg64 .x0) (src : b.readReg64 .x1 = a.readReg64 .x1)
    (len : b.readReg64 .x2 = a.readReg64 .x2) (ret : b.readReg64 .lr = a.readReg64 .lr)
    (running : b.status = .Running) (image : Discv5.Copy.ARM64.ImageLoaded b.pc b.mem)
    (reads : b.mem.canRead (a.readReg64 .x1) (Discv5.Copy.ARM64.size a) = a.mem.canRead (a.readReg64 .x1) (Discv5.Copy.ARM64.size a))
    (writes : b.mem.canWrite (a.readReg64 .x0) (Discv5.Copy.ARM64.size a) = a.mem.canWrite (a.readReg64 .x0) (Discv5.Copy.ARM64.size a))
    (execs : b.mem.canExec (Discv5.Copy.ARM64.continuation a) 4 = a.mem.canExec (Discv5.Copy.ARM64.continuation a) 4) : Discv5.Copy.ARM64.Entry b := by
  have size : Discv5.Copy.ARM64.size b = Discv5.Copy.ARM64.size a := by simp [Discv5.Copy.ARM64.size,len]
  have out : Discv5.Copy.ARM64.destination b = Discv5.Copy.ARM64.destination a := dst
  have input : Discv5.Copy.ARM64.source b = Discv5.Copy.ARM64.source a := src
  have cont : Discv5.Copy.ARM64.continuation b = Discv5.Copy.ARM64.continuation a := ret
  refine ⟨⟨⟨image,running,?_⟩,rfl,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · simpa [pc,cont] using entry.cursor.live.returnSeparate
  · simpa [dst,size,writes] using entry.cursor.writable
  · simpa [src,size,reads] using entry.cursor.readable
  · intro p h; simpa [dst,size] using entry.cursor.codeSeparate p (by simpa [pc] using h)
  · intro p h; simpa [dst,size] using entry.cursor.buffersSeparate p (by simpa [src,size] using h)
  · simpa [pc] using entry.codeValid
  · simpa [input,size] using entry.sourceValid
  · simpa [out,size] using entry.outputValid
  · simpa [sp] using entry.stackAligned
  · simpa [cont] using entry.returnAligned
  · simpa [cont,execs] using entry.returnExecutable

theorem copy_entry_transfer_cells (a b : State) (entry : Discv5.Copy.ARM64.Entry a)
    (pc : b.pc = a.pc) (sp : b.sp = a.sp)
    (dst : b.readReg64 .x0 = a.readReg64 .x0) (src : b.readReg64 .x1 = a.readReg64 .x1)
    (len : b.readReg64 .x2 = a.readReg64 .x2) (ret : b.readReg64 .lr = a.readReg64 .lr)
    (running : b.status = .Running)
    (sourceCells : ∀ i < Discv5.Copy.ARM64.size a, b.mem.cells (a.readReg64 .x1+BitVec.ofNat 64 i) = a.mem.cells (a.readReg64 .x1+BitVec.ofNat 64 i))
    (destCells : ∀ i < Discv5.Copy.ARM64.size a, b.mem.cells (a.readReg64 .x0+BitVec.ofNat 64 i) = a.mem.cells (a.readReg64 .x0+BitVec.ofNat 64 i))
    (returnCells : ∀ i < 4, b.mem.cells (Discv5.Copy.ARM64.continuation a+BitVec.ofNat 64 i) = a.mem.cells (Discv5.Copy.ARM64.continuation a+BitVec.ofNat 64 i))
    (codeCells : ∀ (i : Fin 12) j, j < 4 → b.mem.cells (a.pc+BitVec.ofNat 64 (4*i.val)+BitVec.ofNat 64 j) = a.mem.cells (a.pc+BitVec.ofNat 64 (4*i.val)+BitVec.ofNat 64 j)) : Discv5.Copy.ARM64.Entry b := by
  have image : Discv5.Copy.ARM64.ImageLoaded b.pc b.mem := by
    intro i
    obtain ⟨alignment,exe,word⟩ := entry.cursor.live.image i
    have same := codeCells i
    rw [pc]
    refine ⟨alignment,?_,?_⟩
    · simpa only [Memory.canExec,Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ same] using exe
    · rw [Discv5.ENREndpoint.ARM64.read32_same _ same]; exact word
  apply copy_entry_transfer a b entry pc sp dst src len ret running image
  · exact Discv5.ENREndpoint.ARM64.canRead_same _ _ sourceCells
  · simp only [Memory.canWrite,Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ destCells]
  · simp only [Memory.canExec,Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ returnCells]

theorem copy_entry_from_original_cells (original reached : State)
    (entry : Discv5.Copy.ARM64.Entry (reached.setMem original.mem))
    (sourceCells : ∀ i < Discv5.Copy.ARM64.size reached, reached.mem.cells (reached.readReg64 .x1+BitVec.ofNat 64 i) = original.mem.cells (reached.readReg64 .x1+BitVec.ofNat 64 i))
    (destCells : ∀ i < Discv5.Copy.ARM64.size reached, reached.mem.cells (reached.readReg64 .x0+BitVec.ofNat 64 i) = original.mem.cells (reached.readReg64 .x0+BitVec.ofNat 64 i))
    (returnCells : ∀ i < 4, reached.mem.cells (Discv5.Copy.ARM64.continuation reached+BitVec.ofNat 64 i) = original.mem.cells (Discv5.Copy.ARM64.continuation reached+BitVec.ofNat 64 i))
    (codeCells : ∀ (i : Fin 12) j, j < 4 → reached.mem.cells (reached.pc+BitVec.ofNat 64 (4*i.val)+BitVec.ofNat 64 j) = original.mem.cells (reached.pc+BitVec.ofNat 64 (4*i.val)+BitVec.ofNat 64 j)) :
    Discv5.Copy.ARM64.Entry reached := by
  have running : reached.status = .Running := by simpa [State.setMem] using entry.cursor.live.running
  refine copy_entry_transfer_cells (reached.setMem original.mem) reached entry rfl rfl rfl rfl rfl rfl running ?_ ?_ ?_ ?_
  · exact sourceCells
  · exact destCells
  · exact returnCells
  · exact codeCells

theorem copy_entry_from_frame (original reached : State) (untouched : Address → Prop)
    (entry : Discv5.Copy.ARM64.Entry (reached.setMem original.mem))
    (frame : ∀ a, untouched a → reached.mem.cells a = original.mem.cells a)
    (source : ∀ i < Discv5.Copy.ARM64.size reached, untouched (reached.readReg64 .x1+BitVec.ofNat 64 i))
    (destination : ∀ i < Discv5.Copy.ARM64.size reached, untouched (reached.readReg64 .x0+BitVec.ofNat 64 i))
    (returnCode : ∀ i < 4, untouched (Discv5.Copy.ARM64.continuation reached+BitVec.ofNat 64 i))
    (calleeCode : ∀ (i : Fin 12) j, j < 4 → untouched (reached.pc+BitVec.ofNat 64 (4*i.val)+BitVec.ofNat 64 j)) :
    Discv5.Copy.ARM64.Entry reached := by
  apply copy_entry_from_original_cells original reached entry
  · intro i hi; exact frame _ (source i hi)
  · intro i hi; exact frame _ (destination i hi)
  · intro i hi; exact frame _ (returnCode i hi)
  · intro i j hj; exact frame _ (calleeCode i j hj)
end Discv5.SessionPut.ARM64

namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

def copyEntryProxy (s : State) (pc ret stack dst src : Address) : State :=
  { (((((s.writeReg64 .x0 dst).writeReg64 .x1 src).writeReg64 .x2 32#64).writeReg64 .lr ret).setPC pc) with sp := stack }

theorem copy_proxy_from_entry (s b : State) (pc ret stack dst src : Address)
    (entry : Discv5.Copy.ARM64.Entry (copyEntryProxy s pc ret stack dst src))
    (bpc : b.pc = pc) (bsp : b.sp = stack) (status : b.status = s.status) (mem : b.mem = s.mem)
    (bx0 : b.readReg64 .x0 = dst) (bx1 : b.readReg64 .x1 = src)
    (bx2 : b.readReg64 .x2 = 32#64) (blr : b.readReg64 .lr = ret) : Discv5.Copy.ARM64.Entry b := by
  let a := copyEntryProxy s pc ret stack dst src
  have pcEq : b.pc = a.pc := by simpa [a,copyEntryProxy,State.setPC,State.writeReg64] using bpc
  have spEq : b.sp = a.sp := by simpa [a,copyEntryProxy,State.setPC,State.writeReg64] using bsp
  have memEq : b.mem = a.mem := by simpa [a,copyEntryProxy,State.setPC,State.writeReg64] using mem
  have x0Eq : b.readReg64 .x0 = a.readReg64 .x0 := by simpa [a,copyEntryProxy,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using bx0
  have x1Eq : b.readReg64 .x1 = a.readReg64 .x1 := by simpa [a,copyEntryProxy,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using bx1
  have x2Eq : b.readReg64 .x2 = a.readReg64 .x2 := by simpa [a,copyEntryProxy,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using bx2
  have lrEq : b.readReg64 .lr = a.readReg64 .lr := by simpa [a,copyEntryProxy,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using blr
  have running : b.status = .Running := by
    have h := entry.cursor.live.running
    simpa [a,copyEntryProxy,State.setPC,State.writeReg64,status] using h
  have image : Discv5.Copy.ARM64.ImageLoaded b.pc b.mem := by rw [pcEq,memEq]; exact entry.cursor.live.image
  apply copy_entry_transfer a b entry pcEq spEq x0Eq x1Eq x2Eq lrEq running image
  · rw [memEq]
  · rw [memEq]
  · rw [memEq]
end Discv5.SessionPut.ARM64
