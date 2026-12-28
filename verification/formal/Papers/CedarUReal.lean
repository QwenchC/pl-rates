import Papers.CedarUpper
import Papers.CedarSimple
namespace PL01.Family.TwoQuery.Slate.Upper
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
local instance : NeZero cfg.n := ⟨by decide +kernel⟩
structure Data where
  e : ℝ
  v : Point cfg
namespace Data
variable (Y : Data)
def X : ℝ := (Y.v 0)
def B : ℝ := (Y.v 1)
def Z : ℝ := (Y.v 2)
def U : ℝ := (Y.v 3)
def K : ℝ := (Y.v 4)
def V : ℝ := (Y.v 5)
def T : ℝ := ((Y.X*Y.K)/(Y.Z*(Real.sqrt ((1-(((Y.X*(Y.e*Y.e))/Y.B)*((Y.X*(Y.e*Y.e))/Y.B)))-(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*((Y.X*Y.K)*(Y.X*Y.K)))))))
def R2 : ℝ := (1/(1+((Y.e*Y.U)*(Y.e*Y.U))))
def r2 : ℝ := (1/((1/(Y.B*Y.B))+((Y.e*Y.K)*(Y.e*Y.K))))
def term72 : ℝ := ((Real.sqrt ((((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.V*Y.V))))*(Real.sqrt ((((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.V*Y.V)))))
def term86 : ℝ := ((Y.e*Y.e)*(1/(((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B)))+(((Y.e*Y.e)*(Y.e*Y.e))*(((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))))
def term88 : ℝ := ((Y.e*(1/(((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B)))+(((Y.e*Y.e)*(Y.e*Y.e))*(((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))))/Y.Z)
def term92 : ℝ := (((Real.arctan 1)*2)-(Real.arctan ((Y.e*Y.Z)/(1/(Real.sqrt ((Y.e*Y.e)+(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))))))))
def term94 : ℝ := (Y.term92-(Real.arctan (Y.V*((Y.e*(Y.e*Y.e))*(1/(Real.sqrt ((Y.e*Y.e)+(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))))))))
def term96 : ℝ := (((1/((Y.e*Y.e)+Y.term72))*(Y.V*(Y.e*(Y.e*Y.e))))+((1/(Real.sqrt ((Y.e*Y.e)+(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))))*Y.term94))
def term102 : ℝ := ((1/(Real.sqrt ((Y.e*Y.e)+(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))))*(1/(Real.sqrt ((Y.e*Y.e)+(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))))))
def term103 : ℝ := (((1/(Real.sqrt ((Y.e*Y.e)+(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))))*Y.term94)-((Y.term96-Y.term88)*(1/2)))
def term107 : ℝ := ((Real.sqrt ((((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.V*Y.V))))*(Y.e*(1/((Y.e*Y.e)+Y.term72))))
def term111 : ℝ := (Real.arctan (Y.e/(Real.sqrt ((((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.V*Y.V))))))
def term124 : ℝ := (Y.e*(Y.e*(1/(((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B)))+(((Y.e*Y.e)*(Y.e*Y.e))*(((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))))))
def term134 : ℝ := ((Real.arctan (((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*((Y.e*Y.e)*(1/(Real.sqrt ((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B))))))))-(Real.arctan (Y.T*((Y.e*(Y.e*Y.e))*(1/(Real.sqrt ((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B)))))))))
def term136 : ℝ := ((Y.T*((Y.e*(Y.e*Y.e))*(1/(((Y.e/Y.B)*(Y.e/Y.B))+((Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T)))))))))+((1/(Real.sqrt ((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B)))))*Y.term134))
def term139 : ℝ := ((1/(((Y.e/Y.B)*(Y.e/Y.B))+((Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T)))))))-(1/(((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B)))+(((Y.e*Y.e)*(Y.e*Y.e))*(((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))))
def term143 : ℝ := (((1/(Real.sqrt ((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B)))))*(1/(Real.sqrt ((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B))))))*(((1/(Real.sqrt ((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B)))))*Y.term134)-((1/2)*(Y.term136-(((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*Y.term124)))))
def term155 : ℝ := (((Y.K*(Y.e*Y.r2))+(Y.B*((((Real.arctan 1)*2)-(Real.arctan (Y.e/(Y.B*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))))))-(Real.arctan (Y.K*(Y.e*Y.B))))))-((Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))*(Y.e*(1/(((Y.e/Y.B)*(Y.e/Y.B))+((Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))))))))
def term169 : ℝ := ((Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))*(((1/2)*(Y.term136-(((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*Y.term124)))+((((1/2)*Y.term155)*((Y.e*Y.e)*Y.T))/(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T)))))))
def term174 : ℝ := ((((Y.e*Y.e)*(Y.e*Y.X))*(((1/2)*(Y.term136-(((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*Y.term124)))+((((1/2)*Y.term155)*((Y.e*Y.e)*Y.T))/(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T)))))))/Y.B)
def p : ℝ := (1-Y.e)
def term189 : ℝ := (((((Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))/((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))*(Y.V*((Y.e*Y.e)*(Y.e*Y.e))))/Y.Z)+(((Y.X*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))/Y.T)/(Y.Z*Y.Z)))
def term190 : ℝ := ((Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*(Real.sqrt ((((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.V*Y.V)))))
def term196 : ℝ := ((((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))/(Real.sqrt ((((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.V*Y.V)))))
def term198 : ℝ := (((Y.term102*Y.term103)*(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*(Y.V*((Y.e*Y.e)*(Y.e*Y.e))))))+(((1/2)*(((Y.U*(Y.e*Y.R2))+(1*((((Real.arctan 1)*2)-Y.term111)-(Real.arctan (Y.e*Y.U)))))-Y.term107))*Y.term196))
def term203 : ℝ := ((Y.V*(Y.V*((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))))/(Real.sqrt ((((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.V*Y.V)))))
def term206 : ℝ := (((Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))/((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))*((((Y.term96-Y.term88)*(1/2))*(Y.V*((Y.e*Y.e)*(Y.e*Y.e))))+(((1/2)*(((Y.U*(Y.e*Y.R2))+(1*((((Real.arctan 1)*2)-Y.term111)-(Real.arctan (Y.e*Y.U)))))-Y.term107))*Y.term203)))
def term220 : ℝ := ((((Y.e*(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))/(Y.B*Y.B))*(Y.term143*((Y.e*(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))/(Y.B*Y.B))))+(((Y.X*(Y.e*(0-Y.e)))/Y.B)*(((Y.e*(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))/(Y.B*Y.B))*(2*((1/2)*Y.term139)))))
def term229 : ℝ := (((Y.B*Y.B)*((Y.B*((((Real.arctan 1)*2)-(Real.arctan (Y.e/(Y.B*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))))))-(Real.arctan (Y.K*(Y.e*Y.B)))))-((1/2)*Y.term155)))*((Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))/(Y.B*Y.B)))
def term232 : ℝ := (((Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))/(Y.B*Y.B))*(2*((1/2)*(Y.r2-((Y.e*Y.e)*(1/(((Y.e/Y.B)*(Y.e/Y.B))+((Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))))))))))
def term236 : ℝ := (((((Y.X*(Y.e*(0-Y.e)))/Y.B)*((Y.e*(Y.e*Y.e))*Y.T))/(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T)))))*(((1/2)*Y.term155)*((((Y.X*(Y.e*(0-Y.e)))/Y.B)*((Y.e*(Y.e*Y.e))*Y.T))/(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T)))))))
def term238 : ℝ := ((Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))*(((((Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))/(Y.B*Y.B))*Y.term229)+(((((Y.X*(Y.e*(0-Y.e)))/Y.B)*((Y.e*(Y.e*Y.e))*Y.T))/(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T)))))*Y.term232))+Y.term236))
def term240 : ℝ := (((Y.X*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))/Y.T)*(((Y.T*((Y.e*Y.e)*(Y.e*Y.e)))*(Y.term220+(((Y.X*(Y.e*(0-Y.e)))/Y.B)*(((1/2)*(Y.term136-(((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*Y.term124)))*((Y.X*(Y.e*(0-Y.e)))/Y.B)))))+Y.term238))
def term255 : ℝ := ((1/(Y.Z*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))))*(0*(2*((1/2)*(Y.r2-((Y.e*Y.e)*(1/(((Y.e/Y.B)*(Y.e/Y.B))+((Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T)))))))))))))
def term259 : ℝ := (((0*(((Y.B*Y.B)*((Y.B*((((Real.arctan 1)*2)-(Real.arctan (Y.e/(Y.B*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))))))-(Real.arctan (Y.K*(Y.e*Y.B)))))-((1/2)*Y.term155)))*0))+Y.term255)+((1/(Y.Z*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))))*(((1/2)*Y.term155)*(1/(Y.Z*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T)))))))))
def term261 : ℝ := (((Y.T*((Y.e*Y.e)*(Y.e*Y.e)))*((((1/Y.Z)*(Y.term143*(1/Y.Z)))+(0*((2*((1/2)*Y.term139))*(1/Y.Z))))+(0*(((1/2)*(Y.term136-(((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*Y.term124)))*0))))+((Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))*Y.term259))
def term265 : ℝ := (((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))/(Real.sqrt ((((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.V*Y.V)))))
def term267 : ℝ := ((Y.e*(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1/2)*((1/((Y.e*Y.e)+Y.term72))-Y.term86))))+(((1/2)*(((Y.U*(Y.e*Y.R2))+(1*((((Real.arctan 1)*2)-Y.term111)-(Real.arctan (Y.e*Y.U)))))-Y.term107))*Y.term265))
def res0 : ℝ := ((Y.term267-(Y.e*((((Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*((1/2)*(Y.r2-Y.term86)))/(Y.B*Y.B))-Y.term174)))-((Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*Y.p))
def term272 : ℝ := (((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*(1/(Real.sqrt ((Y.e*Y.e)+(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))))))
def term277 : ℝ := ((0-((Y.B*Y.term272)*(Y.B*Y.term272)))/(Y.B+(1/(Real.sqrt ((Y.e*Y.e)+(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))))))
def term288 : ℝ := ((Y.V*((1/2)*(((Y.U*(Y.e*Y.R2))+(1*((((Real.arctan 1)*2)-Y.term111)-(Real.arctan (Y.e*Y.U)))))-Y.term107)))/(Real.sqrt ((((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.V*Y.V)))))
def term289 : ℝ := (((Real.arctan 1)*(Y.term277+(((Y.B*((Y.e*Y.e)*(Y.e*Y.e)))*((Y.Z*Y.T)*(Y.Z*Y.T)))/((Y.Z*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T)))))*(1+(Y.Z*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))))))))+Y.term288)
def term290 : ℝ := ((1/(((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B)))+(((Y.e*Y.e)*(Y.e*Y.e))*(((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))))*((Y.e*(Y.e*Y.e))*(1/(((Y.e/Y.B)*(Y.e/Y.B))+((Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T)))))))))
def term303 : ℝ := ((Y.term289-((Y.term290*((((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))-((Y.e*Y.T)*(Y.e*Y.T))))/(Y.Z*2)))-((Y.Z*(Y.e*((Y.e*Y.e)*(Y.e*Y.e))))*((Y.T/(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T)))))*(Y.T/(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))))))
def term306 : ℝ := (((Y.e*Y.Z)/(1/(Real.sqrt ((Y.e*Y.e)+(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))))))*((Y.e*Y.Z)/(1/(Real.sqrt ((Y.e*Y.e)+(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))))))
def term316 : ℝ := ((1/(Real.sqrt ((Y.e*Y.e)+(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))))*(Y.e*((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))))
def term318 : ℝ := ((Y.V*(1/(Real.sqrt ((Y.e*Y.e)+(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))))))*(Y.V*(1/(Real.sqrt ((Y.e*Y.e)+(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))))))
def term321 : ℝ := ((Y.V*((Y.e*(Y.e*Y.e))*(1/(Real.sqrt ((Y.e*Y.e)+(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))))))*(Y.V*((Y.e*(Y.e*Y.e))*(1/(Real.sqrt ((Y.e*Y.e)+(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))))))))
def term327 : ℝ := ((Y.term316*((Y.V*(1/(Real.sqrt ((Y.e*Y.e)+(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))))))*Y.term318))*((1/2)*((1/(1+Y.term321))-(realPhi 1 Y.term321))))
def term337 : ℝ := ((1/(1+((Y.e/(Y.B*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))))*(Y.e/(Y.B*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T)))))))))+(realPhi 1 ((Y.e/(Y.B*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))))*(Y.e/(Y.B*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T)))))))))
def term339 : ℝ := (((1/(Y.B*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))))*((1/(Y.B*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))))*(1/(Y.B*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))))))*((1/2)*Y.term337))
def res1 : ℝ := (((Y.term303+(((Y.e*(Y.Z*(Y.Z*Y.Z)))*((1/2)*((1/(1+Y.term306))+(realPhi 1 Y.term306))))/Y.term102))-Y.term327)-(((Y.e*Y.B)/(Y.Z*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))))*(Y.term339-(((Y.B*Y.K)*((Y.B*Y.K)*(Y.B*Y.K)))*((1/2)*((1/(1+((Y.K*(Y.e*Y.B))*(Y.K*(Y.e*Y.B)))))-(realPhi 1 ((Y.K*(Y.e*Y.B))*(Y.K*(Y.e*Y.B))))))))))
def term356 : ℝ := ((Y.e*(1/(((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B)))+(((Y.e*Y.e)*(Y.e*Y.e))*(((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))))+((((Y.e*((1/2)*Y.term139))/Y.Z)+(((1/2)*Y.term155)/(Y.Z*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T)))))))*(Y.Z*2)))
def res2 : ℝ := ((((Y.U*Y.term190)/((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))*((Y.e*Y.R2)+Y.p))-(Y.term189*(Y.term356-((Y.Z*Y.Z)*Y.p))))
def res3 : ℝ := (((((Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))/((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))*Y.term198)+Y.term240)-((2*Y.p)*((Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))
def res4 : ℝ := ((Y.term206+(((Y.X*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))/Y.T)*Y.term261))-(Y.term189*((Y.Z*Y.Z)*Y.p)))
def term374 : ℝ := ((((((Y.e*Y.X)*((1/2)*(Y.r2-Y.term86)))/(Y.B*Y.B))+Y.term169)+(((Y.V*(Y.e*(Y.e*Y.e)))*(Y.term102*Y.term103))-((1/2)*((1/((Y.e*Y.e)+Y.term72))-Y.term86))))+((Y.X*Y.term240)/((Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))
def res5 : ℝ := (Y.term374+(((Y.e*Y.X)*((((Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*((1/2)*(Y.r2-Y.term86)))/(Y.B*Y.B))-Y.term174))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))
def term378 : ℝ := (((1/(Real.sqrt ((Y.e*Y.e)+(((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))))*Y.term94)*(Y.V*((Y.e*Y.e)*(Y.e*Y.e))))
def term379 : ℝ := ((Real.sqrt ((((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.V*Y.V))))*(1*((((Real.arctan 1)*2)-Y.term111)-(Real.arctan (Y.e*Y.U)))))
def term384 : ℝ := ((((1/(Real.sqrt ((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B)))))*Y.term134)*(Y.T*((Y.e*Y.e)*(Y.e*Y.e))))+((Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))*(Y.B*((((Real.arctan 1)*2)-(Real.arctan (Y.e/(Y.B*(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))))))-(Real.arctan (Y.K*(Y.e*Y.B)))))))
def term386 : ℝ := ((((Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))/((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))*(Y.term378+Y.term379))+(((Y.X*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))/Y.T)*Y.term384))
def rate : ℝ := (Y.term386/(Y.term189*(Y.p*((Y.e*Y.R2)+Y.p))))
def term400 : ℝ := (((((1/2)*Y.term139)/(Y.B*Y.B))-(((Y.e*Y.X)*((1/2)*(Y.term136-(((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*Y.term124))))/(Y.B*(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))-(((Y.e*(Y.e*Y.e))*Y.T)*((Y.term143/(Y.B*Y.B))-(((Y.e*Y.X)*((1/2)*Y.term139))/(Y.B*(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))))
def term408 : ℝ := ((1/(((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B)))+(((Y.e*Y.e)*(Y.e*Y.e))*(((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))))*((1/(Y.B*Y.B))-(Y.e*Y.e)))
def term419 : ℝ := ((((1/2)*(Y.term136-(((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*Y.term124)))+((((1/2)*Y.term155)*((Y.e*Y.e)*Y.T))/(Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))))*(((Y.e*Y.X)/(Y.B*Y.B))+((((Y.e*Y.e)*(Y.e*Y.e))*((Y.X/Y.B)*(Y.X/Y.B)))-1)))
def sep : ℝ := (((((((Y.r2*(Y.R2*(((Y.B*Y.K)*(Y.B*Y.K))-(Y.U*Y.U))))/(2*(Y.B*Y.B)))+((1/2)*Y.term408))-(Y.X*Y.p))-(((Y.e*Y.X)*((1/2)*(Y.r2-Y.term86)))/(Y.B*Y.B)))+(Y.term419/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))+((((Y.X*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))/Y.T)*Y.term400)/((Y.Z*Y.Z)*Y.term189)))
def side : ℝ := (1-(Y.e*Y.B))
def loss : ℝ := (Y.R2-((Y.e*Y.e)*Y.r2))
def before : ℝ := (((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))-(Y.e*Y.T))
def tail : ℝ := ((1/Y.Z)-(Y.K*(Y.e*Y.e)))
def term432 : ℝ := (((Y.e*Y.e)*(Y.e*Y.e))*(1/(((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B)))+(((Y.e*Y.e)*(Y.e*Y.e))*(((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))*((1-((Y.e*Y.X)/(Y.B*Y.B)))/(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))))))
def d : ℝ := ((((1/2)*(Y.R2-Y.term432))-((Y.e*Y.e)*((((Y.e*Y.X)*((1/2)*(Y.r2-Y.term86)))/(Y.B*Y.B))+Y.term169)))-(Y.X*((Y.e*Y.e)*Y.p)))
def start : ℝ := (1-(Y.Z*(Y.V*((Y.e*Y.e)*(Y.e*Y.e)))))
def post : ℝ := ((Real.sqrt ((((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))))*((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.V*Y.V))))-(Y.U*(Y.e*Y.e)))
def score : ℝ := (((Y.U*Y.term190)/((1-((Y.e*Y.e)*(Y.e*Y.X)))/(Y.B*(Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B)))))))/Y.term189)
def term457 : ℝ := ((Y.e*((Real.arctan 1)+((1/3)*((Y.e*((Real.arctan 1)+(((Y.e*1)*((Y.e*1)*(Y.e*1)))*(1/3))))*((Y.e*((Real.arctan 1)+(((Y.e*1)*((Y.e*1)*(Y.e*1)))*(1/3))))*(Y.e*((Real.arctan 1)+(((Y.e*1)*((Y.e*1)*(Y.e*1)))*(1/3)))))))))*(Y.e*((Real.arctan 1)+((1/3)*((Y.e*((Real.arctan 1)+(((Y.e*1)*((Y.e*1)*(Y.e*1)))*(1/3))))*((Y.e*((Real.arctan 1)+(((Y.e*1)*((Y.e*1)*(Y.e*1)))*(1/3))))*(Y.e*((Real.arctan 1)+(((Y.e*1)*((Y.e*1)*(Y.e*1)))*(1/3))))))))))
def rate1 : ℝ := (Y.rate-1)
def trend : ℝ := (Y.e+Y.rate)
def term463 : ℝ := (((Real.arctan 1)+((1/3)*((Y.e*((Real.arctan 1)+((1/3)*((Y.e*((Real.arctan 1)+(((Y.e*1)*((Y.e*1)*(Y.e*1)))*(1/3))))*((Y.e*((Real.arctan 1)+(((Y.e*1)*((Y.e*1)*(Y.e*1)))*(1/3))))*(Y.e*((Real.arctan 1)+(((Y.e*1)*((Y.e*1)*(Y.e*1)))*(1/3)))))))))*Y.term457)))*((Real.arctan 1)+((1/3)*((Y.e*((Real.arctan 1)+((1/3)*((Y.e*((Real.arctan 1)+(((Y.e*1)*((Y.e*1)*(Y.e*1)))*(1/3))))*((Y.e*((Real.arctan 1)+(((Y.e*1)*((Y.e*1)*(Y.e*1)))*(1/3))))*(Y.e*((Real.arctan 1)+(((Y.e*1)*((Y.e*1)*(Y.e*1)))*(1/3)))))))))*Y.term457))))
def limit : ℝ := (Y.score-((Y.term463*Y.term463)*(24/25)))
end Data

variable {v : ℝ → Point cfg} {s : ℝ}
def atE (v : ℝ → Point cfg) (s : ℝ) : Data := ⟨s,v s⟩
def Runs (v : ℝ → Point cfg) (s : ℝ) := Follows cfg system tests v s
namespace Runs
variable (H : Runs v s)
include H
lemma eq0 : (atE v s).res0=0 := by
  exact Follows.entry H (0 : Fin cfg.n)
lemma eq1 : (atE v s).res1=0 := by
  exact Follows.entry H (1 : Fin cfg.n)
lemma eq2 : (atE v s).res2=0 := by
  exact Follows.entry H (2 : Fin cfg.n)
lemma eq3 : (atE v s).res3=0 := by
  exact Follows.entry H (3 : Fin cfg.n)
lemma eq4 : (atE v s).res4=0 := by
  exact Follows.entry H (4 : Fin cfg.n)
lemma eq5 : (atE v s).res5=0 := by
  exact Follows.entry H (5 : Fin cfg.n)
lemma X_pos : Test.fact (fun t => (atE v t).X) s .pos := by
  exact Follows.verdict H (e:=obs 0) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=0) (by decide))
lemma B_pos : Test.fact (fun t => (atE v t).B) s .pos := by
  exact Follows.verdict H (e:=obs 1) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=1) (by decide))
lemma Z_pos : Test.fact (fun t => (atE v t).Z) s .pos := by
  exact Follows.verdict H (e:=obs 2) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=2) (by decide))
lemma U_pos : Test.fact (fun t => (atE v t).U) s .pos := by
  exact Follows.verdict H (e:=obs 3) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=3) (by decide))
lemma K_pos : Test.fact (fun t => (atE v t).K) s .pos := by
  exact Follows.verdict H (e:=obs 4) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=4) (by decide))
lemma V_pos : Test.fact (fun t => (atE v t).V) s .pos := by
  exact Follows.verdict H (e:=obs 5) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=5) (by decide))
lemma T_pos : Test.fact (fun t => (atE v t).T) s .pos := by
  exact Follows.verdict H (e:=obs 6) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=6) (by decide))
lemma p_pos : Test.fact (fun t => (atE v t).p) s .pos := by
  exact Follows.verdict H (e:=obs 7) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=7) (by decide))
lemma side_pos : Test.fact (fun t => (atE v t).side) s .pos := by
  exact Follows.verdict H (e:=obs 8) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=8) (by decide))
lemma loss_pos : Test.fact (fun t => (atE v t).loss) s .pos := by
  exact Follows.verdict H (e:=obs 9) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=9) (by decide))
lemma before_pos : Test.fact (fun t => (atE v t).before) s .pos := by
  exact Follows.verdict H (e:=obs 10) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=10) (by decide))
lemma tail_pos : Test.fact (fun t => (atE v t).tail) s .pos := by
  exact Follows.verdict H (e:=obs 11) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=11) (by decide))
lemma d_pos : Test.fact (fun t => (atE v t).d) s .pos := by
  exact Follows.verdict H (e:=obs 12) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=12) (by decide))
lemma start_pos : Test.fact (fun t => (atE v t).start) s .pos := by
  exact Follows.verdict H (e:=obs 13) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=13) (by decide))
lemma post_pos : Test.fact (fun t => (atE v t).post) s .pos := by
  exact Follows.verdict H (e:=obs 14) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=14) (by decide))
lemma rate1_pos : Test.fact (fun t => (atE v t).rate1) s .pos := by
  exact Follows.verdict H (e:=obs 15) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=15) (by decide))
lemma limit_pos : Test.fact (fun t => (atE v t).limit) s .pos := by
  exact Follows.verdict H (e:=obs 16) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=16) (by decide))
lemma trend_up : Test.fact (fun t => (atE v t).trend) s .up := by
  exact Follows.verdict H (e:=obs 17) (k:=.up) (by
    exact List.getElem_mem (l:=tests) (n:=17) (by decide))
lemma sep_posOrUp : Test.fact (fun t => (atE v t).sep) s .posOrUp := by
  exact Follows.verdict H (e:=obs 18) (k:=.posOrUp) (by
    exact List.getElem_mem (l:=tests) (n:=18) (by decide))
end Runs
end
end PL01.Family.TwoQuery.Slate.Upper
