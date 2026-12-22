import ImportedProofs.Secp256k1Sign.StepSaveRowsRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}


variable {K L : Word → Prop} {j : Input}

def openingRows (stack scratch events : Word) (size : Nat) : ReadRows :=
  saveRows stack ++ [[Access.read (scratch+0) .double],[],[]] ++
    if size < 65536 then [] else [[Access.read (events + 8) .double],[],[Access.read (events + 16) .double],[],[]]

def openingData (s : CPU) (i : Input) :=
  cursorData (prepare.map ordinary) s ++ cursorData (scratchTest.map ordinary) (opened s) ++
    if i.scratch < 65536 then [] else cursorData (rangeCode.map ordinary) (testedScratch s)

theorem Permit.opening (a : Permit P L K l base s i) :
    openingData s i = openingRows (s.reg 2) (s.reg 13) (s.reg 12) i.scratch := by
  have f : Opened s (opened s) := open_frame s
  have ip : (opened s).pc = base+40 := f.pc.trans (by rw [a.entry.pc])
  have test : Kept (opened s) (testedScratch s) := (scratch_effect _ base ip).2.2
  rw [openingData,openingRows,save_rows s,scratch_data,f.scratch]
  split
  · rfl
  · rw [range_data,test.args 19 (by decide),f.events]

theorem PublicCall.opening (pub : PublicCall s t i j)
    (a : Permit P L K l base s i) {Q M R} (d : Permit Q M R l base t j) :
    openingData s i = openingData t j := by
  rw [a.opening,d.opening,pub.stack,pub.scratch,pub.events,pub.request.scratch]

theorem Permit.output_at_scan (a : Permit P L K l base s i)
    (_space : 65536 ≤ i.scratch) :
    ((scanning s).reg 21) = (s.reg 14) := by
  have f : Opened s (opened s) := open_frame s
  have ip : (opened s).pc = base+40 := f.pc.trans (by rw [a.entry.pc])
  have test : Kept (opened s) (testedScratch s) := (scratch_effect _ base ip).2.2
  have r : Range (testedScratch s) (scanning s) := range_effect _
  exact (r.args 21 (by decide) (by decide)).trans ((test.args 21 (by decide)).trans f.actions)

end Discv5.Step.RISCV64
