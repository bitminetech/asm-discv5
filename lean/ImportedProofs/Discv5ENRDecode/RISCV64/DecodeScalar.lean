import ImportedProofs.Discv5ENRDecode.RISCV64.DecodeHead
import ImportedProofs.Discv5ENRDecode.RISCV64.DecodePrefix
import ImportedProofs.Discv5ENRDecode.RISCV64.DecodePairs
import ImportedProofs.Discv5ENRDecode.RISCV64.DecodeFields
import ImportedProofs.Discv5ENRDecode.RISCV64.DecodeAuth

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.LogDistance.RISCV64 (Machine Site Encoding)
open Discv5.RISCV64.LinuxRAM (run_pure run_bind run_map)

theorem decoded (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (integerM : (currentlyEnabled .Ext_M).run m = .ok true m)
    {multiplyOnly : Bool} (optionalM : (currentlyEnabled .Ext_Zmmul).run m = .ok multiplyOnly m)
    {linked : LinkedImage} {site : Site} (inside : site ∈ sites linked) :
    site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites, List.mem_append, or_assoc] at inside
  rcases inside with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact decode_part0 m compressed landingPads site h
  · exact decode_part1 m compressed landingPads site h
  · exact decode_part2 m compressed landingPads linked site h
  · exact decode_part3 m compressed landingPads site h
  · exact decode_part4 m compressed landingPads site h
  · exact decode_part5 m compressed landingPads site h
  · exact decode_part6 m compressed landingPads integerM optionalM site h
  · exact decode_part7 m compressed landingPads site h
  · exact decode_part8 m compressed landingPads site h
  · exact decode_part9 m compressed landingPads site h
  · exact decode_part10 m compressed landingPads site h
  · exact decode_part11 m compressed landingPads site h
  · exact decode_part12 m compressed landingPads site h
  · exact decode_part13 m compressed landingPads site h
  · exact decode_part14 m compressed landingPads site h
  · exact decode_part15 m compressed landingPads site h
  · exact decode_part16 m compressed landingPads linked site h
  · exact decode_part17 m compressed landingPads site h
  · exact decode_part18 m compressed landingPads linked site h
  · exact decode_part19 m compressed landingPads site h
  · exact decode_part20 m compressed landingPads site h

end Discv5.ENRDecode.RISCV64
