import Proofs.Discv5SessionPutARM64CopyView
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

/-- Original-memory permissions and region conditions for one 32-byte copy. -/
structure CopyAccess (s : State) (pc ret stack dst src : Address) : Prop where
  loaded : Discv5.Copy.ARM64.ImageLoaded pc s.mem
  running : s.status = .Running
  returnSeparate : ¬ Discv5.Copy.ARM64.Within pc 48 ret
  writable : s.mem.canWrite dst 32 = true
  readable : s.mem.canRead src 32 = true
  codeSeparate : ∀ a, Discv5.Copy.ARM64.Within pc 48 a → ¬ Discv5.Copy.ARM64.Within dst 32 a
  buffersSeparate : ∀ a, Discv5.Copy.ARM64.Within src 32 a → ¬ Discv5.Copy.ARM64.Within dst 32 a
  codeValid : Region.Valid ⟨pc,48⟩
  sourceValid : Region.Valid ⟨src,32⟩
  outputValid : Region.Valid ⟨dst,32⟩
  stackAligned : stack.toNat % 16 = 0
  returnAligned : ret.toNat % 4 = 0
  returnExecutable : s.mem.canExec ret 4 = true

theorem copy_proxy_of_access (s : State) (pc ret stack dst src : Address)
    (h : CopyAccess s pc ret stack dst src) :
    Discv5.Copy.ARM64.Entry (copyEntryProxy s pc ret stack dst src) := by
  let simpl := copyEntryProxy s pc ret stack dst src
  have hpc : simpl.pc = pc := by simp [simpl,copyEntryProxy,State.setPC,State.writeReg64]
  have hsp : simpl.sp = stack := rfl
  have hm : simpl.mem = s.mem := rfl
  have hs : simpl.status = s.status := rfl
  have h0 : simpl.readReg64 .x0 = dst := by simp [simpl,copyEntryProxy,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write]
  have h1 : simpl.readReg64 .x1 = src := by simp [simpl,copyEntryProxy,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write]
  have h2 : simpl.readReg64 .x2 = 32#64 := by simp [simpl,copyEntryProxy,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write]
  have hlr : Discv5.Copy.ARM64.continuation simpl = ret := by simp [simpl,copyEntryProxy,Discv5.Copy.ARM64.continuation,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write]
  change Discv5.Copy.ARM64.Entry simpl
  refine ⟨⟨⟨?_,?_,?_⟩,rfl,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hpc,hm] using h.loaded
  · simpa only [hs] using h.running
  · simpa only [hpc,hlr] using h.returnSeparate
  · simpa [Discv5.Copy.ARM64.size,h0,h2,hm] using h.writable
  · simpa [Discv5.Copy.ARM64.size,h1,h2,hm] using h.readable
  · simpa [Discv5.Copy.ARM64.size,hpc,h0,h2] using h.codeSeparate
  · simpa [Discv5.Copy.ARM64.size,h0,h1,h2] using h.buffersSeparate
  · simpa only [hpc] using h.codeValid
  · simpa [Discv5.Copy.ARM64.source,Discv5.Copy.ARM64.size,h1,h2] using h.sourceValid
  · simpa [Discv5.Copy.ARM64.destination,Discv5.Copy.ARM64.size,h0,h2] using h.outputValid
  · simpa only [hsp] using h.stackAligned
  · simpa only [hlr] using h.returnAligned
  · simpa only [hlr,hm] using h.returnExecutable
end Discv5.SessionPut.ARM64
