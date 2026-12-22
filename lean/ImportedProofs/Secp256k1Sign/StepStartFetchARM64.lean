import ImportedProofs.Secp256k1Sign.StepCapacityFetchARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000


open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {l : LinkLayout} {base : Word} {s t u initial : State} {P : Word → Prop}
  {b : Stream} {p n total visits : Nat}

open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)

def opened (s : State) := runDecoded prepare s
def testedScratch (s : State) := runDecoded scratchTest (opened s)
def scanning (s : State) := runDecoded rangeCode (testedScratch s)

structure Begin (l : LinkLayout) (base : Word) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  code : (image l base).CodeLoaded s.mem
  frame : SaveAccess s
  read : (opened s).mem.canRead ((opened s).readReg64 (.gpr 22)) 8 = true

theorem Begin.fetch (h : Begin l base s) :
    Run l base s (decodedEvents prepare s) (opened s) ∧
    Run l base (opened s) (decodedEvents scratchTest (opened s)) (testedScratch s) ∧
    (testedScratch s).pc = base + (if scratchSize (opened s) < 65536 then 680 else 68) ∧
    Kept (opened s) (testedScratch s) ∧ (testedScratch s).status = .Running := by
  have init : Fragment l base s prepare :=
    .atIndex l 0 prepare rfl (by decide +kernel) (by simpa using h.pc)
  have f := open_frame s h.frame
  have entry := init.run h.code (f.live.trans h.live)
  have ip : (opened s).pc = base + 52 := f.pc.trans (by rw [h.pc])
  obtain ⟨branch,k⟩ := scratch_effect _ base ip h.read
  have test := Fragment.atIndex (base := base) l 13 scratchTest rfl (by decide +kernel) ip
  have live := k.live.trans (f.live.trans h.live)
  exact ⟨entry,test.run (entry.keeps_code h.code) live,branch,k,live⟩

theorem Begin.short (h : Begin l base s) (small : scratchSize (opened s) < 65536) (n capacity : Nat) :
    CapacityExit (testedScratch s) base (preflight (scratchSize (opened s)) b n capacity) := by
  obtain ⟨_,_,ip,k,_⟩ := h.fetch
  rw [if_pos small] at ip
  rw [preflight,if_pos small]
  exact ⟨ip,k.status.trans (open_frame s h.frame).short⟩

structure StreamStart (b : Stream) (s : State) (n : Nat) : Prop where
  offset : s.mem.canRead (s.readReg64 .x21 + 8) 8 = true
  size : s.mem.canRead (s.readReg64 .x21 + 16) 8 = true
  length : (count s).toNat = n
  ordered : (start s).toNat + n < 2^64
  aligned : (start s).toNat % 8 = 0
  contents : EventBytes s.mem.read8 (start s) b 0 n

theorem Begin.ready (h : Begin l base s) (space : 65536 ≤ scratchSize (opened s))
    (a : StreamStart b (testedScratch s) total) :
    Run l base (testedScratch s) (decodedEvents rangeCode (testedScratch s)) (scanning s) ∧
    inScan base b (scanning s) 0 total ∧ counter (scanning s) = 0 ∧
    (scanning s).status = .Running ∧ (image l base).CodeLoaded (scanning s).mem := by
  obtain ⟨f,g,ip,_,live⟩ := h.fetch
  rw [if_neg (Nat.not_lt.mpr space)] at ip
  have range := range_effect _ a.offset a.size
  have path := Fragment.atIndex (base := base) l 17 rangeCode rfl (by decide +kernel) ip
  have text := g.keeps_code (f.keeps_code h.code)
  have run := path.run text (range.live.trans live)
  refine ⟨run,⟨?_,?_⟩,?_,range.live.trans live,run.keeps_code text⟩
  · rw [scanning,range.pc,ip,BitVec.add_assoc]; rfl
  · rw [scanning,position,limit,eventCount,range.cursor,range.stop,range.total,range.memory]
    apply Pending.start
    exact ⟨by rw [BitVec.toNat_add,a.length,Nat.mod_eq_of_lt a.ordered],a.aligned,a.contents⟩
  · rw [counter,eventCount,scanning,range.total]; rfl

end Discv5.Step.ARM64
