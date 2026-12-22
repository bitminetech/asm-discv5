import ImportedProofs.Secp256k1Sign.StepSaveRowsARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}


variable {K L : Word → Prop} {j : Input}

def openingRows (stack scratch events : Word) (size : Nat) : ReadRows :=
  saveRows stack ++ [[⟨false,scratch+0,8⟩],[],[],[]] ++
    if size < 65536 then [] else [[⟨false,events + 8,8⟩],[],[⟨false,events + 16,8⟩],[],[]]

def openingData (s : State) (i : Input) :=
  cursorData prepare s ++ cursorData scratchTest (opened s) ++
    if i.scratch < 65536 then [] else cursorData rangeCode (testedScratch s)

theorem Permit.opening (a : Permit P L K l base s i) :
    openingData s i = openingRows (s.sp) (s.readReg64 .x3) (s.readReg64 .x2) i.scratch := by
  have f : Opened s (opened s) := open_frame s a.entry.frame
  have test := a.entry.fetch.2.2.2.1
  rw [openingData,openingRows,save_rows a.entry,scratch_data,f.scratch]
  split
  · rfl
  · rw [range_data,show (testedScratch s).readReg64 .x21 = s.readReg64 .x2 from
      (test.args 21 (by decide)).trans f.events]

theorem PublicCall.opening (pub : PublicCall s t i j)
    (a : Permit P L K l base s i) {Q M R} (d : Permit Q M R l base t j) :
    openingData s i = openingData t j := by
  rw [a.opening,d.opening,pub.stack,pub.scratch,pub.events,pub.request.scratch]

theorem Permit.output_at_scan (a : Permit P L K l base s i)
    (space : 65536 ≤ i.scratch) :
    ((scanning s).readReg64 (.gpr 23)) = (s.readReg64 .x4) := by
  have f : Opened s (opened s) := open_frame s a.entry.frame
  have test := a.entry.fetch.2.2.2.1
  have data := (a.survey.scan space).stream
  have r : Range (testedScratch s) (scanning s) := range_effect _ data.offset data.size
  exact (r.args 23 (by decide) (by decide)).trans ((test.args 23 (by decide)).trans f.actions)

end Discv5.Step.ARM64
