import ImportedProofs.Discv5HashARM64.KeccakRun
import ImportedProofs.Discv5HashARM64.Restore

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (runRoundCode)

def restoreWords (calls : CallWords) : List (BitVec 32) := ((words calls).drop 25).take 7

theorem restore_steps (base : Address) (calls : CallWords) (s : State)
    (loaded : (program base calls).CodeLoaded s.mem) (pc : s.pc = base + 100#64)
    (running : s.status = .Running)
    (aligned : ({s with sp := s.sp + 336#64} : State).spAligned = true)
    (readable : ∀ i < 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (336 + 8*i)) 8 = true) :
    Steps (program base calls) s (reload s) := by
  let mid := (reload s).setPC (s.pc + 28#64)
  have sequential : SequentialWords (restoreWords calls) := by
    apply sequentialWords_of_all
    change ([0x910543ff#32, 0xa94573fb#32, 0xa9446bf9#32, 0xa94363f7#32,
      0xa9425bf5#32, 0xa94153f3#32, 0xa8c67bfd#32].all fun word =>
      (Option.map sequentialInstruction (decode word)).getD false) = true
    decide +kernel
  have identity (i : Nat) (fit : i < (restoreWords calls).length) :
      (restoreWords calls)[i] = (words calls)[25+i]! := by
    have small : i < 7 := fit
    have covered : 25+i < (words calls).length := by change 25+i < 33; omega
    simp only [restoreWords, List.getElem_take, List.getElem_drop]
    rw [getElem!_pos (words calls) _ covered]
  have run : runWords (restoreWords calls) s = some mid := by
    rw [runWords_decode]
    have decoded : (restoreWords calls).mapM decode = some (epilogue.take 7) := by
      change [0x910543ff#32, 0xa94573fb#32, 0xa9446bf9#32, 0xa94363f7#32,
        0xa9425bf5#32, 0xa94153f3#32, 0xa8c67bfd#32].mapM decode = some (epilogue.take 7)
      decide +kernel
    rw [decoded]
    change some (runRoundCode (epilogue.take 7) s) = some mid
    rw [epilogue_prefix_effect s aligned readable]
  obtain ⟨throughLoads, atRet⟩ := wrapper_sequential base calls (restoreWords calls) s mid 25 sequential
    (by change 32 ≤ 33; decide) identity pc loaded run running
  have retPC : mid.pc = base + 128#64 := atRet
  have fetch : (program base calls).fetch mid.pc = some (.ret .lr) := by
    rw [retPC]
    exact (wrapper_fetch base calls ⟨32, by decide⟩).trans
      (show decode 0xd65f03c0#32 = _ from by decide +kernel)
  have transition : Step (program base calls) mid (reload s) := by
    exact .exec (show mid.status = .Running from running)
      (loaded_fetch_of_fetch (show (program base calls).CodeLoaded mid.mem from loaded) fetch)
  exact steps_join throughLoads (.step transition (.refl _))

end Discv5.Hash.ARM64
