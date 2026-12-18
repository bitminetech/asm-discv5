import Proofs.Discv5DeriveKeysARM64Call

namespace Discv5.DeriveKeys.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine)

set_option maxRecDepth 32768
set_option maxHeartbeats 8500000

inductive Setup where
  | salt | extract | label | ids | expand

def Setup.offset : Setup → Nat
  | .salt => 0x68
  | .extract => 0x90
  | .label => 0xc4
  | .ids => 0xec
  | .expand => 0xf8

def Setup.code : Setup → List Instr
  | .salt => saltCode
  | .extract => extractCode
  | .label => labelCode
  | .ids => idsCode
  | .expand => expandCode

def Setup.edge : Setup → Call
  | .salt => .salt
  | .extract => .extract
  | .label => .label
  | .ids => .ids
  | .expand => .expand

theorem Setup.checked (block : Setup) (layout : LinkLayout) :
    checkStraightLine (image layout) block.offset block.code = true := by
  obtain ⟨_, _, _, salt, extract, label, ids, expand, _, _⟩ := body_decoded layout
  cases block
  · exact salt
  · exact extract
  · exact label
  · exact ids
  · exact expand

end Discv5.DeriveKeys.ARM64
